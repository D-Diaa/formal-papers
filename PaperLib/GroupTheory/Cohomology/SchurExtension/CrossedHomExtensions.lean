/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.GroupExtension.Basic
public import Mathlib.GroupTheory.GroupExtension.Defs
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import TauCeti.Algebra.GroupAction.Trivial
public import TauCeti.GroupTheory.GroupExtension.Cohomology
public import TauCeti.GroupTheory.GroupExtension.FactorSetOfSection
public import TauCeti.GroupTheory.GroupExtension.Of.FactorSet

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.GroupWithZero.Action.End
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# Low-Degree Group Cohomology, Schreier Extension Classification, and Abelian Schur–Zassenhaus

This module develops inhomogeneous low-degree group cohomology for a group `G` acting on an abelian
group `A` (`CommGroup A` with `MulDistribMulAction G A`), relates `H¹(G, A)` and `H²(G, A)` to
complement conjugacy and group extensions, establishes restriction, finite-index corestriction,
cocycle averaging, and finite-group annihilation, and deduces the abelian-kernel Schur–Zassenhaus
theorem under standard Lean axioms.

## Main definitions and results

* `CrossedHom`, `principalCrossedHom`, `principalCrossedHomSubgroup`, `FirstCohomology`:
  inhomogeneous `1`-cocycles modulo principal crossed homomorphisms, with `CommGroup` structure,
  `firstCohomologyEquivH1`, `firstCohomologyAddEquivH1`, and
  `firstCohomologyMulEquivMonoidHomOfTrivial`.
* `crossedHomEquivSplitting`, `isConj_iff_div_mem_principal`,
  `firstCohomology_bijects_complementConjClasses`: bijection between `FirstCohomology G A` and
  `A`-conjugacy classes of splittings of `A ⋊ G`.
* `FactorSetTwoCocycle`, `SecondCohomology`, `AbelianExtension`, `AbelianExtensionClasses`,
  `secondCohomology_bijects_abelianExtensions`,
  `secondCohomology_bijects_abelianExtensions_zero_iff_splitting`: Schreier's bijection between
  `H²(G, A)` and equivalence classes of abelian extensions inducing the given action.
* `resFirstCohomology`, `coresFirstCohomology`, `coresFirstCohomology_comp_resFirstCohomology`,
  `resFactorSet`, `resSecondCohomology`, `card_pow_firstCohomology_eq_one`,
  `card_nsmul_secondCohomology_eq_zero`: restriction, transfer, and annihilation by `|G|` and `|A|`.
* `firstCohomology_subsingleton_of_coprime`, `secondCohomology_subsingleton_of_coprime`,
  `schurZassenhaus_abelianKernel_splits`: vanishing in the coprime regime and existence/conjugacy
  of splittings for extensions with finite abelian kernel of coprime order, plus concrete coprime
  and non-coprime sharpness witnesses.

## Universe note

`CrossedHom`, `FirstCohomology`, `FactorSetTwoCocycle`, `AbelianExtension`, corestriction,
averaging, and `schurZassenhaus_abelianKernel_splits` are universe-polymorphic. Results interfacing
directly with `Rep.ofMulDistribMulAction G A` live in `Type` since `ℤ : Type`.
-/

public section

namespace GroupTheory.InverseWreathCohom

open groupCohomology

universe u v w

/-! ## Section 1: Inhomogeneous 1-Cocycles (`CrossedHom`) and `H¹(G, A)` -/

section CrossedHom

variable (G : Type u) (A : Type v) [Group G] [CommGroup A] [MulDistribMulAction G A]

/-- An inhomogeneous `1`-cocycle (crossed homomorphism) `f : G → A` satisfying
`f (g * h) = f g * g • f h`. -/
structure CrossedHom where
  /-- The underlying function of a crossed homomorphism. -/
  toFun : G → A
  /-- The crossed homomorphism (multiplicative `1`-cocycle) law. -/
  map_mul' : ∀ g h : G, toFun (g * h) = toFun g * g • toFun h

namespace CrossedHom

variable {G A}

instance instFunLike : FunLike (CrossedHom G A) G A where
  coe := toFun
  coe_injective := by rintro ⟨_, _⟩ ⟨_, _⟩ rfl; rfl

@[simp] theorem coe_mk (f : G → A) (hf : ∀ g h : G, f (g * h) = f g * g • f h) :
    ⇑(mk f hf) = f := (rfl)

@[ext] theorem ext {f₁ f₂ : CrossedHom G A} (h : ∀ g : G, f₁ g = f₂ g) : f₁ = f₂ :=
  DFunLike.ext _ _ h

/-- The crossed homomorphism law written in terms of function coercion. -/
theorem map_mul (f : CrossedHom G A) (g h : G) : f (g * h) = f g * g • f h :=
  f.map_mul' g h

@[simp] theorem map_one (f : CrossedHom G A) : f 1 = 1 := by
  have h := f.map_mul 1 1
  rw [mul_one, one_smul] at h
  exact mul_left_cancel (by simpa only [mul_one] using h.symm)

@[simp] theorem map_inv (f : CrossedHom G A) (g : G) : f g⁻¹ = g⁻¹ • (f g)⁻¹ := by
  have h := f.map_mul g⁻¹ g
  rw [inv_mul_cancel, f.map_one] at h
  have h' : f g⁻¹ * g⁻¹ • f g = 1 := h.symm
  rw [mul_eq_one_iff_eq_inv] at h'
  simpa only [smul_inv'] using h'

instance instCommGroup : CommGroup (CrossedHom G A) where
  mul f₁ f₂ :=
    { toFun g := f₁ g * f₂ g
      map_mul' g h := by rw [f₁.map_mul, f₂.map_mul, smul_mul']; ac_rfl }
  one := { toFun _ := 1, map_mul' _ _ := by simp }
  inv f := { toFun g := (f g)⁻¹, map_mul' g h := by rw [f.map_mul, mul_inv, smul_inv'] }
  div f₁ f₂ :=
    { toFun g := f₁ g / f₂ g
      map_mul' g h := by rw [f₁.map_mul, f₂.map_mul, smul_div', div_mul_div_comm] }
  mul_assoc _ _ _ := ext fun _ ↦ mul_assoc _ _ _
  one_mul _ := ext fun _ ↦ one_mul _
  mul_one _ := ext fun _ ↦ mul_one _
  inv_mul_cancel _ := ext fun _ ↦ inv_mul_cancel _
  mul_comm _ _ := ext fun _ ↦ mul_comm _ _
  div_eq_mul_inv _ _ := ext fun _ ↦ div_eq_mul_inv _ _

@[simp] theorem mul_apply (f₁ f₂ : CrossedHom G A) (g : G) : (f₁ * f₂) g = f₁ g * f₂ g := (rfl)

@[simp] theorem one_apply (g : G) : (1 : CrossedHom G A) g = 1 := (rfl)

@[simp] theorem inv_apply (f : CrossedHom G A) (g : G) : f⁻¹ g = (f g)⁻¹ := (rfl)

@[simp] theorem div_apply (f₁ f₂ : CrossedHom G A) (g : G) : (f₁ / f₂) g = f₁ g / f₂ g := (rfl)

@[simp] theorem pow_apply (f : CrossedHom G A) (n : ℕ) (g : G) : (f ^ n) g = f g ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, ih]

@[simp] theorem zpow_apply (f : CrossedHom G A) (n : ℤ) (g : G) : (f ^ n) g = f g ^ n := by
  cases n with
  | ofNat n => simp
  | negSucc n => simp [zpow_negSucc]

/-- Every `CrossedHom` satisfies Mathlib's `groupCohomology.IsMulCocycle₁`. -/
theorem isMulCocycle₁ (f : CrossedHom G A) : IsMulCocycle₁ (⇑f) :=
  fun g h ↦ by rw [f.map_mul, mul_comm]

/-- Construct a `CrossedHom` from a function satisfying `groupCohomology.IsMulCocycle₁`. -/
def ofIsMulCocycle₁ {f : G → A} (hf : IsMulCocycle₁ f) : CrossedHom G A where
  toFun := f
  map_mul' g h := by rw [hf g h, mul_comm]

@[simp] theorem ofIsMulCocycle₁_apply {f : G → A} (hf : IsMulCocycle₁ f) (g : G) :
    ofIsMulCocycle₁ hf g = f g := (rfl)

variable (G A) in
/-- Equivalence between `CrossedHom G A` and `{ f : G → A // IsMulCocycle₁ f }`. -/
def equivIsMulCocycle₁ :
    CrossedHom G A ≃ { f : G → A // IsMulCocycle₁ f } where
  toFun f := ⟨f, f.isMulCocycle₁⟩
  invFun f := ofIsMulCocycle₁ f.2
  left_inv _ := ext fun _ ↦ rfl
  right_inv _ := Subtype.ext rfl

section LowDegreeCocycles

variable {G₀ A₀ : Type} [Group G₀] [CommGroup A₀] [MulDistribMulAction G₀ A₀]

/-- View a `CrossedHom` as an element of `groupCohomology.cocycles₁`. -/
def toCocycles₁ (f : CrossedHom G₀ A₀) : cocycles₁ (Rep.ofMulDistribMulAction G₀ A₀) :=
  cocyclesOfIsMulCocycle₁ f.isMulCocycle₁

@[simp] theorem toCocycles₁_apply (f : CrossedHom G₀ A₀) (g : G₀) :
    f.toCocycles₁ g = Additive.ofMul (f g) := (rfl)

/-- View an element of `groupCohomology.cocycles₁` as a `CrossedHom`. -/
def ofCocycles₁ (f : cocycles₁ (Rep.ofMulDistribMulAction G₀ A₀)) : CrossedHom G₀ A₀ :=
  ofIsMulCocycle₁ (isMulCocycle₁_of_mem_cocycles₁ (M := A₀) _ f.2)

@[simp] theorem ofCocycles₁_apply (f : cocycles₁ (Rep.ofMulDistribMulAction G₀ A₀)) (g : G₀) :
    ofCocycles₁ f g = Additive.toMul (f g) := (rfl)

variable (G₀ A₀) in
/-- Bijection between `CrossedHom G A` and `groupCohomology.cocycles₁`. -/
def equivCocycles₁ :
    CrossedHom G₀ A₀ ≃ cocycles₁ (Rep.ofMulDistribMulAction G₀ A₀) where
  toFun := toCocycles₁
  invFun := ofCocycles₁
  left_inv _ := ext fun _ ↦ rfl
  right_inv _ := cocycles₁_ext fun _ ↦ rfl

variable (G₀ A₀) in
/-- Additive isomorphism between `Additive (CrossedHom G A)` and `groupCohomology.cocycles₁`. -/
def addEquivCocycles₁ :
    Additive (CrossedHom G₀ A₀) ≃+ cocycles₁ (Rep.ofMulDistribMulAction G₀ A₀) where
  toEquiv := Additive.toMul.trans (equivCocycles₁ G₀ A₀)
  map_add' f₁ f₂ := cocycles₁_ext fun g ↦ by
    change Additive.ofMul ((f₁.toMul * f₂.toMul) g) =
      Additive.ofMul (f₁.toMul g) + Additive.ofMul (f₂.toMul g)
    rw [CrossedHom.mul_apply, ofMul_mul]

end LowDegreeCocycles

end CrossedHom

variable {G A} in
/-- The principal crossed homomorphism (`1`-coboundary) `g ↦ g • a / a`. -/
def principalCrossedHom (a : A) : CrossedHom G A where
  toFun g := g • a / a
  map_mul' g h := by
    rw [mul_smul, smul_div', div_mul_div_comm, mul_comm (g • a), mul_div_mul_right_eq_div]

variable {G A} in
@[simp] theorem principalCrossedHom_apply (a : A) (g : G) :
    principalCrossedHom a g = g • a / a := (rfl)

/-- The group homomorphism `A →* CrossedHom G A` sending `a` to `principalCrossedHom a`. -/
def principalCrossedHomHom : A →* CrossedHom G A where
  toFun := principalCrossedHom
  map_one' := CrossedHom.ext fun g ↦ by simp
  map_mul' a b := CrossedHom.ext fun g ↦ by
    simp only [principalCrossedHom_apply, CrossedHom.mul_apply, smul_mul', div_mul_div_comm]

@[simp] theorem principalCrossedHomHom_apply (a : A) :
    principalCrossedHomHom G A a = principalCrossedHom a := (rfl)

/-- The subgroup of principal crossed homomorphisms (`1`-coboundaries) inside `CrossedHom G A`. -/
def principalCrossedHomSubgroup : Subgroup (CrossedHom G A) :=
  (principalCrossedHomHom G A).range

variable {G A} in
@[simp] theorem mem_principalCrossedHomSubgroup_iff {f : CrossedHom G A} :
    f ∈ principalCrossedHomSubgroup G A ↔ ∃ a : A, ∀ g : G, g • a / a = f g := by
  simp only [principalCrossedHomSubgroup, MonoidHom.mem_range, principalCrossedHomHom_apply,
    CrossedHom.ext_iff, principalCrossedHom_apply]

variable {G A} in
/-- Membership in `principalCrossedHomSubgroup` coincides with `IsMulCoboundary₁`. -/
theorem mem_principalCrossedHomSubgroup_iff_isMulCoboundary₁ {f : CrossedHom G A} :
    f ∈ principalCrossedHomSubgroup G A ↔ IsMulCoboundary₁ (⇑f) :=
  mem_principalCrossedHomSubgroup_iff

/-- The first cohomology group `H¹(G, A)`, realized as crossed homomorphisms modulo principal
crossed homomorphisms. -/
abbrev FirstCohomology :=
  CrossedHom G A ⧸ principalCrossedHomSubgroup G A

section FirstCohomologyAPI

variable {G A}

/-- The canonical quotient homomorphism `CrossedHom G A →* FirstCohomology G A`. -/
def firstCohomologyMk : CrossedHom G A →* FirstCohomology G A :=
  QuotientGroup.mk' (principalCrossedHomSubgroup G A)

theorem firstCohomologyMk_eq_mk (f : CrossedHom G A) :
    firstCohomologyMk f = QuotientGroup.mk f := (rfl)

@[simp] theorem firstCohomologyMk_eq_one_iff (f : CrossedHom G A) :
    firstCohomologyMk f = 1 ↔ f ∈ principalCrossedHomSubgroup G A :=
  QuotientGroup.eq_one_iff f

theorem firstCohomologyMk_eq_iff (f₁ f₂ : CrossedHom G A) :
    firstCohomologyMk f₁ = firstCohomologyMk f₂ ↔ f₁ / f₂ ∈ principalCrossedHomSubgroup G A := by
  rw [← div_eq_one, ← map_div, firstCohomologyMk_eq_one_iff]

/-- When `G` acts trivially on `A`, `FirstCohomology G A` is canonically isomorphic to `G →* A`. -/
def firstCohomologyMulEquivMonoidHomOfTrivial (h : ∀ (g : G) (a : A), g • a = a) :
    FirstCohomology G A ≃* (G →* A) :=
  let toHom : CrossedHom G A →* (G →* A) :=
    { toFun f := { toFun := f, map_one' := f.map_one, map_mul' g₁ g₂ := by rw [f.map_mul, h] }
      map_one' := MonoidHom.ext fun _ ↦ rfl
      map_mul' f₁ f₂ := MonoidHom.ext fun g ↦ CrossedHom.mul_apply f₁ f₂ g }
  let liftHom : FirstCohomology G A →* (G →* A) :=
    QuotientGroup.lift (principalCrossedHomSubgroup G A) toHom <| by
      intro f hf
      rcases mem_principalCrossedHomSubgroup_iff.1 hf with ⟨a, ha⟩
      ext g
      have hg := ha g
      rw [h, div_self'] at hg
      exact hg.symm
  { toFun := liftHom
    invFun φ := firstCohomologyMk { toFun := φ, map_mul' g₁ g₂ := by rw [map_mul, h] }
    left_inv x := by
      induction x using QuotientGroup.induction_on with
      | H f => change firstCohomologyMk _ = firstCohomologyMk f; congr 1
    right_inv _ := MonoidHom.ext fun _ ↦ rfl
    map_mul' := liftHom.map_mul }

@[simp] theorem firstCohomologyMulEquivMonoidHomOfTrivial_mk (h : ∀ (g : G) (a : A), g • a = a)
    (f : CrossedHom G A) (g : G) :
    firstCohomologyMulEquivMonoidHomOfTrivial h (firstCohomologyMk f) g = f g := (rfl)

end FirstCohomologyAPI

section FirstCohomologyH1

variable (G₀ A₀ : Type) [Group G₀] [CommGroup A₀] [MulDistribMulAction G₀ A₀]

private theorem toCocycles₁_mem_coboundaries₁_iff (f : CrossedHom G₀ A₀) :
    ⇑f.toCocycles₁ ∈ coboundaries₁ (Rep.ofMulDistribMulAction G₀ A₀) ↔
      f ∈ principalCrossedHomSubgroup G₀ A₀ := by
  constructor
  · rintro ⟨a, ha⟩
    rw [mem_principalCrossedHomSubgroup_iff]
    exact ⟨Additive.toMul a, fun g ↦ Additive.ofMul.injective (congrFun ha g)⟩
  · intro hf
    exact (coboundariesOfIsMulCoboundary₁
      (mem_principalCrossedHomSubgroup_iff_isMulCoboundary₁.1 hf)).2

/-- Additive isomorphism between `Additive (FirstCohomology G A)` and Mathlib's
`groupCohomology.H1 (Rep.ofMulDistribMulAction G A)`. -/
noncomputable def firstCohomologyAddEquivH1 :
    Additive (FirstCohomology G₀ A₀) ≃+ H1 (Rep.ofMulDistribMulAction G₀ A₀) := by
  let φ : CrossedHom G₀ A₀ →* Multiplicative (H1 (Rep.ofMulDistribMulAction G₀ A₀)) :=
    { toFun f := Multiplicative.ofAdd (H1π (Rep.ofMulDistribMulAction G₀ A₀) f.toCocycles₁)
      map_one' := by
        have h1 : (1 : CrossedHom G₀ A₀).toCocycles₁ = 0 :=
          cocycles₁_ext fun _ ↦ by
            change Additive.ofMul ((1 : CrossedHom G₀ A₀) _) = 0
            rw [CrossedHom.one_apply, ofMul_one]
        change Multiplicative.ofAdd (H1π _ (1 : CrossedHom G₀ A₀).toCocycles₁) = 1
        rw [h1, map_zero]; rfl
      map_mul' f₁ f₂ := by
        have hm : (f₁ * f₂).toCocycles₁ = f₁.toCocycles₁ + f₂.toCocycles₁ :=
          cocycles₁_ext fun g ↦ by
            change Additive.ofMul ((f₁ * f₂) g) = Additive.ofMul (f₁ g) + Additive.ofMul (f₂ g)
            rw [CrossedHom.mul_apply, ofMul_mul]
        change Multiplicative.ofAdd (H1π _ (f₁ * f₂).toCocycles₁) = _
        rw [hm, map_add]; rfl }
  let liftφ : FirstCohomology G₀ A₀ →* Multiplicative (H1 (Rep.ofMulDistribMulAction G₀ A₀)) :=
    QuotientGroup.lift (principalCrossedHomSubgroup G₀ A₀) φ <| by
      intro f hf
      change Multiplicative.ofAdd (H1π _ f.toCocycles₁) = 1
      have hz : H1π (Rep.ofMulDistribMulAction G₀ A₀) f.toCocycles₁ = 0 :=
        (H1π_eq_zero_iff _).2 ((toCocycles₁_mem_coboundaries₁_iff G₀ A₀ f).2 hf)
      rw [hz]; rfl
  have hbij : Function.Bijective liftφ := by
    refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
    · induction x using QuotientGroup.induction_on with
      | H f₁ =>
        induction y using QuotientGroup.induction_on with
        | H f₂ =>
          have heq := (H1π_eq_iff _ _).1 (Multiplicative.ofAdd.injective hxy)
          have hdiv : ⇑(f₁ / f₂).toCocycles₁ = ⇑f₁.toCocycles₁ - ⇑f₂.toCocycles₁ := by
            ext g
            change Additive.ofMul ((f₁ / f₂) g) = Additive.ofMul (f₁ g) - Additive.ofMul (f₂ g)
            rw [CrossedHom.div_apply, ofMul_div]
          rw [← hdiv, toCocycles₁_mem_coboundaries₁_iff] at heq
          exact (firstCohomologyMk_eq_iff f₁ f₂).2 heq
    · induction y using H1_induction_on with
      | _ c =>
        refine ⟨firstCohomologyMk (CrossedHom.ofCocycles₁ c), ?_⟩
        have hc : (CrossedHom.ofCocycles₁ c).toCocycles₁ = c := cocycles₁_ext fun _ ↦ rfl
        change Multiplicative.ofAdd (H1π _ (CrossedHom.ofCocycles₁ c).toCocycles₁) =
          Multiplicative.ofAdd (H1π _ c)
        rw [hc]
  exact (MulEquiv.ofBijective liftφ hbij).toAdditive

/-- Explicit bijection between `FirstCohomology G A` and Mathlib's
`groupCohomology.H1 (Rep.ofMulDistribMulAction G A)`. -/
noncomputable def firstCohomologyEquivH1 :
    FirstCohomology G₀ A₀ ≃ H1 (Rep.ofMulDistribMulAction G₀ A₀) :=
  Additive.ofMul.trans (firstCohomologyAddEquivH1 G₀ A₀).toEquiv

@[simp] theorem firstCohomologyEquivH1_mk (f : CrossedHom G₀ A₀) :
    firstCohomologyEquivH1 G₀ A₀ (firstCohomologyMk f) =
      H1π (Rep.ofMulDistribMulAction G₀ A₀) f.toCocycles₁ := (rfl)

end FirstCohomologyH1

/-! ### Complement Conjugacy Classification for Split Extensions -/

section ComplementConjugacy

variable {G A}

/-- Bijection between crossed homomorphisms `CrossedHom G A` and splittings of `A ⋊ G`, sending
`f` to `g ↦ ⟨f g, g⟩`. -/
def crossedHomEquivSplitting :
    CrossedHom G A ≃
      (SemidirectProduct.toGroupExtension (MulDistribMulAction.toMulAut G A)).Splitting where
  toFun f :=
    { toFun g := ⟨f g, g⟩
      map_one' := SemidirectProduct.ext f.map_one rfl
      map_mul' g h := SemidirectProduct.ext (f.map_mul g h) rfl
      rightInverse_rightHom _ := rfl }
  invFun s :=
    { toFun g := (s g).left
      map_mul' g h := by
        have hm := congrArg SemidirectProduct.left (map_mul s g h)
        simpa only [SemidirectProduct.mul_left, SemidirectProduct.right_splitting,
          MulDistribMulAction.toMulAut_apply, MulDistribMulAction.toMulEquiv_apply] using hm }
  left_inv _ := CrossedHom.ext fun _ ↦ rfl
  right_inv s := DFunLike.ext _ _ fun g ↦
    SemidirectProduct.ext rfl (SemidirectProduct.right_splitting s g).symm

@[simp] theorem crossedHomEquivSplitting_apply_left (f : CrossedHom G A) (g : G) :
    (crossedHomEquivSplitting f g).left = f g := (rfl)

@[simp] theorem crossedHomEquivSplitting_apply_right (f : CrossedHom G A) (g : G) :
    (crossedHomEquivSplitting f g).right = g := (rfl)

@[simp] theorem crossedHomEquivSplitting_symm_apply
    (s : (SemidirectProduct.toGroupExtension (MulDistribMulAction.toMulAut G A)).Splitting)
    (g : G) :
    crossedHomEquivSplitting.symm s g = (s g).left := (rfl)

/-- Two splittings of `A ⋊ G` are `A`-conjugate if and only if the quotient of their associated
crossed homomorphisms is a principal crossed homomorphism. -/
theorem isConj_iff_div_mem_principal (f₁ f₂ : CrossedHom G A) :
    (SemidirectProduct.toGroupExtension (MulDistribMulAction.toMulAut G A)).IsConj
      (crossedHomEquivSplitting f₁) (crossedHomEquivSplitting f₂) ↔
      f₁ / f₂ ∈ principalCrossedHomSubgroup G A := by
  rw [GroupExtension.IsConj, mem_principalCrossedHomSubgroup_iff]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a⁻¹, fun g ↦ ?_⟩
    have hg := congrArg SemidirectProduct.left (congrFun ha g)
    simp only [SemidirectProduct.toGroupExtension_inl, SemidirectProduct.mul_left,
      SemidirectProduct.mul_right, SemidirectProduct.left_inl, SemidirectProduct.right_inl,
      SemidirectProduct.inv_left, inv_one, one_mul, crossedHomEquivSplitting_apply_left,
      crossedHomEquivSplitting_apply_right, MulDistribMulAction.toMulAut_apply,
      MulDistribMulAction.toMulEquiv_apply, one_smul] at hg
    rw [CrossedHom.div_apply, hg, smul_inv', div_inv_eq_mul, eq_div_iff_mul_eq']
    ac_rfl
  · rintro ⟨a, ha⟩
    refine ⟨a⁻¹, funext fun g ↦ ?_⟩
    ext
    · have hg := ha g
      rw [CrossedHom.div_apply, eq_div_iff_mul_eq'] at hg
      simp only [SemidirectProduct.toGroupExtension_inl, SemidirectProduct.mul_left,
        SemidirectProduct.mul_right, SemidirectProduct.left_inl, SemidirectProduct.right_inl,
        SemidirectProduct.inv_left, inv_one, one_mul, crossedHomEquivSplitting_apply_left,
        crossedHomEquivSplitting_apply_right, MulDistribMulAction.toMulAut_apply,
        MulDistribMulAction.toMulEquiv_apply, one_smul, inv_inv, ← hg, div_eq_mul_inv]
      ac_rfl
    · simp only [SemidirectProduct.toGroupExtension_inl, SemidirectProduct.mul_right,
        SemidirectProduct.right_inl, SemidirectProduct.inv_right, inv_one, one_mul, mul_one,
        crossedHomEquivSplitting_apply_right]

variable (G A) in
/-- **Complement conjugacy classification**: explicit equivalence between `H¹(G, A)` and the
`A`-conjugacy classes of splittings of `1 → A → A ⋊ G → G → 1`. -/
def firstCohomologyEquivComplementConjClasses :
    FirstCohomology G A ≃
      (SemidirectProduct.toGroupExtension (MulDistribMulAction.toMulAut G A)).ConjClasses where
  toFun := Quotient.lift (fun f ↦ Quotient.mk _ (crossedHomEquivSplitting f)) fun f₁ f₂ h ↦ by
    apply Quotient.sound
    change (SemidirectProduct.toGroupExtension (MulDistribMulAction.toMulAut G A)).IsConj _ _
    rw [isConj_iff_div_mem_principal]
    have hinv := inv_mem (QuotientGroup.leftRel_apply.mp h)
    simpa only [mul_inv_rev, inv_inv, div_eq_mul_inv, mul_comm] using hinv
  invFun := Quotient.lift (fun s ↦ firstCohomologyMk (crossedHomEquivSplitting.symm s))
    fun s₁ s₂ h ↦ by
      rw [firstCohomologyMk_eq_iff, ← isConj_iff_div_mem_principal]
      have hconj : (SemidirectProduct.toGroupExtension
          (MulDistribMulAction.toMulAut G A)).IsConj s₁ s₂ := h
      simpa only [Equiv.apply_symm_apply] using hconj
  left_inv x := by
    induction x using QuotientGroup.induction_on with
    | H f =>
      change firstCohomologyMk (crossedHomEquivSplitting.symm (crossedHomEquivSplitting f)) =
        firstCohomologyMk f
      rw [Equiv.symm_apply_apply]
  right_inv c := by
    induction c using Quotient.inductionOn with
    | h s =>
      change Quotient.mk _ (crossedHomEquivSplitting (crossedHomEquivSplitting.symm s)) =
        Quotient.mk _ s
      rw [Equiv.apply_symm_apply]

@[simp] theorem firstCohomologyEquivComplementConjClasses_mk (f : CrossedHom G A) :
    firstCohomologyEquivComplementConjClasses G A (firstCohomologyMk f) =
      Quotient.mk _ (crossedHomEquivSplitting f) := (rfl)

variable (G A) in
/-- **Complement conjugacy classification**: `H¹(G, A)` bijects canonically with the
`A`-conjugacy classes of splittings of `1 → A → A ⋊ G → G → 1`. -/
theorem firstCohomology_bijects_complementConjClasses :
    ∃ e : FirstCohomology G A ≃
      (SemidirectProduct.toGroupExtension (MulDistribMulAction.toMulAut G A)).ConjClasses,
      ∀ f : CrossedHom G A,
        e (firstCohomologyMk f) = Quotient.mk _ (crossedHomEquivSplitting f) :=
  ⟨firstCohomologyEquivComplementConjClasses G A,
    firstCohomologyEquivComplementConjClasses_mk⟩

end ComplementConjugacy

end CrossedHom

/-! ## Section 2: Normalized 2-Cocycles, `H²(G, A)`, and Schreier's Extension Theorem -/

section SecondCohomology

/-- Normalized multiplicative `2`-cocycles of `G` valued in `A`, reusing `TauCeti.FactorSet`. -/
abbrev FactorSetTwoCocycle (G : Type u) (A : Type v) [Group G] [CommGroup A]
    [MulDistribMulAction G A] :=
  TauCeti.FactorSet G A

/-- The second group cohomology `H²(G, A) = groupCohomology.H2 (Rep.ofMulDistribMulAction G A)`. -/
noncomputable abbrev SecondCohomology (G A : Type) [Group G] [CommGroup A]
    [MulDistribMulAction G A] :=
  H2 (Rep.ofMulDistribMulAction G A)

/-- An extension `1 → A → E → G → 1` of `G` by the abelian kernel `A` inducing the prescribed
`G`-action on `A`. -/
structure AbelianExtension (G : Type u) (A : Type v) [Group G] [CommGroup A]
    [MulDistribMulAction G A] where
  /-- The middle group of the extension. -/
  carrier : Type (max u v)
  /-- The group structure on the middle group. -/
  [group : Group carrier]
  /-- The underlying `GroupExtension` exact sequence. -/
  ext : GroupExtension A carrier G
  /-- Compatibility between conjugation in `carrier` and the given `G`-action on `A`. -/
  inducesAction : TauCeti.GroupExtension.InducesAction ext

namespace AbelianExtension

variable {G : Type u} {A : Type v} [Group G] [CommGroup A] [MulDistribMulAction G A]

instance instGroup (X : AbelianExtension G A) : Group X.carrier := X.group

/-- The abelian extension built from a normalized factor set `α : FactorSetTwoCocycle G A`. -/
@[expose] def ofFactorSet (α : FactorSetTwoCocycle G A) : AbelianExtension G A where
  carrier := α.Extension
  group := inferInstance
  ext := α.groupExtension
  inducesAction := TauCeti.GroupExtension.inducesAction_groupExtension α

/-- Two abelian extensions of `G` by `A` are equivalent if there exists an equivalence of
`GroupExtension`s between them. -/
def IsEquiv (X Y : AbelianExtension G A) : Prop :=
  Nonempty (X.ext.Equiv Y.ext)

theorem isEquiv_equivalence : Equivalence (IsEquiv (G := G) (A := A)) where
  refl X := ⟨GroupExtension.Equiv.refl X.ext⟩
  symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
  trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩

variable (G A) in
/-- Setoid of equivalence of abelian extensions of `G` by `A` inducing the given action. -/
def setoid : Setoid (AbelianExtension G A) where
  r := IsEquiv
  iseqv := isEquiv_equivalence

variable (G A) in
/-- Equivalence classes of abelian extensions of `G` by `A` inducing the given action. -/
abbrev AbelianExtensionClasses :=
  Quotient (setoid G A)

end AbelianExtension

export AbelianExtension (AbelianExtensionClasses)

private def transportSplitting {A : Type u} {E₁ : Type v} {E₂ : Type w} {G : Type*}
    [Group A] [Group E₁] [Group E₂] [Group G]
    {S₁ : GroupExtension A E₁ G} {S₂ : GroupExtension A E₂ G}
    (e : S₁.Equiv S₂) (s : S₁.Splitting) : S₂.Splitting where
  toMonoidHom := e.toMulEquiv.toMonoidHom.comp s.toMonoidHom
  rightInverse_rightHom g := by
    change S₂.rightHom (e (s g)) = g
    rw [GroupExtension.Equiv.rightHom_map, s.rightHom_splitting]

private theorem nonempty_splitting_of_equiv {A : Type u} {E₁ : Type v} {E₂ : Type w} {G : Type*}
    [Group A] [Group E₁] [Group E₂] [Group G]
    {S₁ : GroupExtension A E₁ G} {S₂ : GroupExtension A E₂ G}
    (e : S₁.Equiv S₂) (h : Nonempty S₁.Splitting) : Nonempty S₂.Splitting :=
  h.elim fun s ↦ ⟨transportSplitting e s⟩

section SchreierBijection

variable (G A : Type) [Group G] [CommGroup A] [MulDistribMulAction G A]

private noncomputable def extensionToH2 (X : AbelianExtension G A) : SecondCohomology G A :=
  let σ := TauCeti.GroupExtension.normalizeSection X.ext.surjInvRightHom
  (TauCeti.GroupExtension.factorSet σ
    (TauCeti.GroupExtension.normalizeSection_one _) X.inducesAction).cohomologyClass

private theorem extensionToH2_eq_of_section (X : AbelianExtension G A) (σ : X.ext.Section)
    (hσ : σ 1 = 1) :
    extensionToH2 G A X =
      (TauCeti.GroupExtension.factorSet σ hσ X.inducesAction).cohomologyClass :=
  TauCeti.GroupExtension.cohomologyClass_factorSet_eq _ σ
    (TauCeti.GroupExtension.normalizeSection_one _) hσ X.inducesAction

private theorem extensionToH2_eq_of_isEquiv {X Y : AbelianExtension G A}
    (h : AbelianExtension.IsEquiv X Y) :
    extensionToH2 G A X = extensionToH2 G A Y :=
  (TauCeti.GroupExtension.nonempty_equiv_iff_cohomologyClass_factorSet_eq _ _
    (TauCeti.GroupExtension.normalizeSection_one _)
    (TauCeti.GroupExtension.normalizeSection_one _) X.inducesAction Y.inducesAction).1 h

/-- **Schreier's classification of abelian extensions**: explicit bijection between `H²(G, A)` and
equivalence classes of extensions `1 → A → E → G → 1` inducing the given `G`-action on `A`. -/
noncomputable def secondCohomologyEquivAbelianExtensions :
    SecondCohomology G A ≃ AbelianExtensionClasses G A := by
  let fromQuot : Quotient (TauCeti.FactorSet.isCohomologousSetoid G A) →
      AbelianExtensionClasses G A :=
    Quotient.lift (fun α ↦ Quotient.mk _ (AbelianExtension.ofFactorSet α)) fun α β h ↦ by
      apply Quotient.sound
      have hcohom : α.cohomologyClass = β.cohomologyClass :=
        TauCeti.FactorSet.isCohomologous_iff_cohomologyClass_eq.1
          (TauCeti.FactorSet.isCohomologousSetoid_apply.1 h)
      exact TauCeti.FactorSet.nonempty_groupExtensionEquiv α β
        ((TauCeti.FactorSet.cohomologyClass_eq_iff α β).1 hcohom)
  let toFun : SecondCohomology G A → AbelianExtensionClasses G A :=
    fun x ↦ fromQuot ((TauCeti.FactorSet.cohomologyClassEquiv G A).symm x)
  let invFun : AbelianExtensionClasses G A → SecondCohomology G A :=
    Quotient.lift (extensionToH2 G A) fun _ _ h ↦ extensionToH2_eq_of_isEquiv G A h
  refine ⟨toFun, invFun, ?_, ?_⟩
  · intro x
    obtain ⟨α, rfl⟩ := TauCeti.FactorSet.exists_cohomologyClass_eq x
    have hsymm : (TauCeti.FactorSet.cohomologyClassEquiv G A).symm α.cohomologyClass =
        Quotient.mk _ α := by
      rw [← TauCeti.FactorSet.cohomologyClassEquiv_apply_mk α, Equiv.symm_apply_apply]
    change invFun (fromQuot ((TauCeti.FactorSet.cohomologyClassEquiv G A).symm α.cohomologyClass)) =
      α.cohomologyClass
    rw [hsymm]
    change extensionToH2 G A (AbelianExtension.ofFactorSet α) = α.cohomologyClass
    rw [extensionToH2_eq_of_section G A (AbelianExtension.ofFactorSet α) α.canonicalSection
      α.canonicalSection_one]
    exact congrArg TauCeti.FactorSet.cohomologyClass
      (TauCeti.GroupExtension.factorSet_canonicalSection α)
  · intro c
    induction c using Quotient.inductionOn with
    | h X =>
      let σ := TauCeti.GroupExtension.normalizeSection X.ext.surjInvRightHom
      let α := TauCeti.GroupExtension.factorSet σ
        (TauCeti.GroupExtension.normalizeSection_one _) X.inducesAction
      change fromQuot ((TauCeti.FactorSet.cohomologyClassEquiv G A).symm α.cohomologyClass) =
        Quotient.mk _ X
      have hsymm : (TauCeti.FactorSet.cohomologyClassEquiv G A).symm α.cohomologyClass =
          Quotient.mk _ α := by
        rw [← TauCeti.FactorSet.cohomologyClassEquiv_apply_mk α, Equiv.symm_apply_apply]
      rw [hsymm]
      apply Quotient.sound
      exact ⟨TauCeti.GroupExtension.factorSetToGroupExtensionEquiv σ
        (TauCeti.GroupExtension.normalizeSection_one _) X.inducesAction⟩

@[simp] theorem secondCohomologyEquivAbelianExtensions_apply_cohomologyClass
    (α : FactorSetTwoCocycle G A) :
    secondCohomologyEquivAbelianExtensions G A α.cohomologyClass =
      Quotient.mk _ (AbelianExtension.ofFactorSet α) := by
  apply (secondCohomologyEquivAbelianExtensions G A).symm.injective
  rw [Equiv.symm_apply_apply]
  change α.cohomologyClass = extensionToH2 G A (AbelianExtension.ofFactorSet α)
  rw [extensionToH2_eq_of_section G A (AbelianExtension.ofFactorSet α) α.canonicalSection
    α.canonicalSection_one]
  exact (congrArg TauCeti.FactorSet.cohomologyClass
    (TauCeti.GroupExtension.factorSet_canonicalSection α)).symm

theorem secondCohomologyEquivAbelianExtensions_symm_mk (X : AbelianExtension G A)
    (σ : X.ext.Section) (hσ : σ 1 = 1) :
    (secondCohomologyEquivAbelianExtensions G A).symm (Quotient.mk _ X) =
      (TauCeti.GroupExtension.factorSet σ hσ X.inducesAction).cohomologyClass :=
  extensionToH2_eq_of_section G A X σ hσ

/-- An abelian extension class corresponds to `0 ∈ H²(G, A)` under Schreier's bijection if and
only if it admits a splitting. -/
theorem secondCohomologyEquivAbelianExtensions_symm_eq_zero_iff_splitting
    (X : AbelianExtension G A) :
    (secondCohomologyEquivAbelianExtensions G A).symm (Quotient.mk _ X) = 0 ↔
      Nonempty X.ext.Splitting := by
  let σ := TauCeti.GroupExtension.normalizeSection X.ext.surjInvRightHom
  let hσ := TauCeti.GroupExtension.normalizeSection_one X.ext.surjInvRightHom
  rw [secondCohomologyEquivAbelianExtensions_symm_mk G A X σ hσ,
    ← TauCeti.FactorSet.nonempty_splitting_iff_cohomologyClass_eq_zero]
  let e := TauCeti.GroupExtension.factorSetToGroupExtensionEquiv σ hσ X.inducesAction
  exact ⟨nonempty_splitting_of_equiv e, nonempty_splitting_of_equiv e.symm⟩

/-- A class `x : H²(G, A)` vanishes if and only if the corresponding extension class in
`AbelianExtensionClasses G A` splits. -/
theorem secondCohomology_bijects_abelianExtensions_zero_iff_splitting
    (x : SecondCohomology G A) :
    x = 0 ↔ ∃ X : AbelianExtension G A,
      secondCohomologyEquivAbelianExtensions G A x = Quotient.mk _ X ∧
      Nonempty X.ext.Splitting := by
  constructor
  · intro hx
    refine ⟨AbelianExtension.ofFactorSet (TauCeti.FactorSet.trivial G A), ?_,
      ⟨TauCeti.FactorSet.trivialSplitting G A⟩⟩
    rw [hx, ← TauCeti.FactorSet.cohomologyClass_trivial (G := G) (M := A),
      secondCohomologyEquivAbelianExtensions_apply_cohomologyClass]
  · rintro ⟨X, hX, hsplit⟩
    have hx : x = (secondCohomologyEquivAbelianExtensions G A).symm (Quotient.mk _ X) := by
      rw [← hX, Equiv.symm_apply_apply]
    rw [hx, secondCohomologyEquivAbelianExtensions_symm_eq_zero_iff_splitting]
    exact hsplit

/-- **Schreier's classification of abelian extensions**: `H²(G, A)` bijects canonically with
equivalence classes of extensions `1 → A → E → G → 1` inducing the given `G`-action on `A`,
sending each factor set class to its extension class and `0` to the split extension class. -/
theorem secondCohomology_bijects_abelianExtensions :
    ∃ e : SecondCohomology G A ≃ AbelianExtensionClasses G A,
      (∀ α : FactorSetTwoCocycle G A,
        e α.cohomologyClass = Quotient.mk _ (AbelianExtension.ofFactorSet α)) ∧
      (∀ X : AbelianExtension G A,
        e.symm (Quotient.mk _ X) = 0 ↔ Nonempty X.ext.Splitting) :=
  ⟨secondCohomologyEquivAbelianExtensions G A,
    secondCohomologyEquivAbelianExtensions_apply_cohomologyClass G A,
    secondCohomologyEquivAbelianExtensions_symm_eq_zero_iff_splitting G A⟩

end SchreierBijection

end SecondCohomology

/-! ## Section 3: Restriction, Corestriction/Averaging, and Finite-Group Annihilation -/

section RestrictionCorestriction

variable {G : Type u} {A : Type v} [Group G] [CommGroup A] [MulDistribMulAction G A]

/-- Restriction of a crossed homomorphism to a subgroup `H ≤ G`. -/
def CrossedHom.res (H : Subgroup G) : CrossedHom G A →* CrossedHom H A where
  toFun f := { toFun h := f h.1, map_mul' h₁ h₂ := f.map_mul h₁.1 h₂.1 }
  map_one' := CrossedHom.ext fun _ ↦ rfl
  map_mul' f₁ f₂ := CrossedHom.ext fun h ↦ CrossedHom.mul_apply f₁ f₂ h.1

@[simp] theorem CrossedHom.res_apply (H : Subgroup G) (f : CrossedHom G A) (h : H) :
    f.res H h = f h.1 := (rfl)

/-- Restriction homomorphism `H¹(G, A) →* H¹(H, A)` for a subgroup `H ≤ G`. -/
def resFirstCohomology (H : Subgroup G) : FirstCohomology G A →* FirstCohomology H A :=
  QuotientGroup.lift (principalCrossedHomSubgroup G A)
    (firstCohomologyMk.comp (CrossedHom.res H)) <| by
      intro f hf
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, firstCohomologyMk_eq_one_iff,
        mem_principalCrossedHomSubgroup_iff]
      rcases mem_principalCrossedHomSubgroup_iff.1 hf with ⟨a, ha⟩
      exact ⟨a, fun h ↦ ha h.1⟩

@[simp] theorem resFirstCohomology_mk (H : Subgroup G) (f : CrossedHom G A) :
    resFirstCohomology H (firstCohomologyMk f) = firstCohomologyMk (f.res H) := (rfl)

/-- Restriction of a factor set to a subgroup `H ≤ G`. -/
def resFactorSet (H : Subgroup G) (α : FactorSetTwoCocycle G A) : FactorSetTwoCocycle H A where
  toFun p := α (p.1.1, p.2.1)
  isMulCocycle₂' h₁ h₂ h₃ := α.isMulCocycle₂ h₁.1 h₂.1 h₃.1
  map_one_one' := α.map_one_one

@[simp] theorem resFactorSet_apply (H : Subgroup G) (α : FactorSetTwoCocycle G A) (p : H × H) :
    resFactorSet H α p = α (p.1.1, p.2.1) := (rfl)

section ResSecondCohomology

variable {G₀ A₀ : Type} [Group G₀] [CommGroup A₀] [MulDistribMulAction G₀ A₀]

private def resCocycles₂ (H : Subgroup G₀) :
    cocycles₂ (Rep.ofMulDistribMulAction G₀ A₀) →+
      cocycles₂ (Rep.ofMulDistribMulAction H A₀) where
  toFun c :=
    ⟨fun p ↦ c (p.1.1, p.2.1),
      (cocyclesOfIsMulCocycle₂ (G := H) (M := A₀)
        (f := fun p : H × H ↦ Additive.toMul (c (p.1.1, p.2.1)))
        (fun h₁ h₂ h₃ ↦ isMulCocycle₂_of_mem_cocycles₂ (G := G₀) (M := A₀) _ c.2
          h₁.1 h₂.1 h₃.1)).2⟩
  map_zero' := cocycles₂_ext fun _ _ ↦ rfl
  map_add' _ _ := cocycles₂_ext fun _ _ ↦ rfl

private theorem resCocycles₂_maps_coboundaries₂ (H : Subgroup G₀)
    (c : cocycles₂ (Rep.ofMulDistribMulAction G₀ A₀))
    (hc : ⇑c ∈ coboundaries₂ (Rep.ofMulDistribMulAction G₀ A₀)) :
    ⇑(resCocycles₂ H c) ∈ coboundaries₂ (Rep.ofMulDistribMulAction H A₀) := by
  obtain ⟨x, hx⟩ := isMulCoboundary₂_of_mem_coboundaries₂ (G := G₀) (M := A₀) _ hc
  exact (coboundariesOfIsMulCoboundary₂ (G := H) (M := A₀)
    (f := fun p : H × H ↦ Additive.toMul (c (p.1.1, p.2.1)))
    ⟨fun h ↦ x h.1, fun h₁ h₂ ↦ hx h₁.1 h₂.1⟩).2

/-- Restriction homomorphism `H²(G, A) →+ H²(H, A)` for a subgroup `H ≤ G`. -/
noncomputable def resSecondCohomology (H : Subgroup G₀) :
    SecondCohomology G₀ A₀ →+ SecondCohomology H A₀ := by
  let f : SecondCohomology G₀ A₀ → SecondCohomology H A₀ := fun x ↦
    H2π (Rep.ofMulDistribMulAction H A₀)
      (resCocycles₂ H (TauCeti.FactorSet.exists_cohomologyClass_eq x).choose.toCocycles₂)
  have hf_eq : ∀ c : cocycles₂ (Rep.ofMulDistribMulAction G₀ A₀),
      f (H2π (Rep.ofMulDistribMulAction G₀ A₀) c) =
        H2π (Rep.ofMulDistribMulAction H A₀) (resCocycles₂ H c) := by
    intro c
    dsimp only [f]
    rw [H2π_eq_iff]
    have hEq := (TauCeti.FactorSet.exists_cohomologyClass_eq
      (H2π (Rep.ofMulDistribMulAction G₀ A₀) c)).choose_spec
    rw [TauCeti.FactorSet.cohomologyClass_def, H2π_eq_iff] at hEq
    have hres := resCocycles₂_maps_coboundaries₂ H
      ((TauCeti.FactorSet.exists_cohomologyClass_eq
        (H2π (Rep.ofMulDistribMulAction G₀ A₀) c)).choose.toCocycles₂ - c) hEq
    rw [map_sub] at hres
    exact hres
  refine
    { toFun := f
      map_zero' := by
        have h0 : (0 : SecondCohomology G₀ A₀) =
            H2π (Rep.ofMulDistribMulAction G₀ A₀) 0 := (map_zero _).symm
        rw [h0, hf_eq, map_zero, map_zero]
      map_add' x y := by
        induction x using H2_induction_on with
        | _ cx =>
          induction y using H2_induction_on with
          | _ cy => rw [← map_add, hf_eq, map_add, map_add, hf_eq, hf_eq] }

@[simp] theorem resSecondCohomology_cohomologyClass (H : Subgroup G₀)
    (α : FactorSetTwoCocycle G₀ A₀) :
    resSecondCohomology H α.cohomologyClass = (resFactorSet H α).cohomologyClass := by
  let β := (TauCeti.FactorSet.exists_cohomologyClass_eq α.cohomologyClass).choose
  have hβ : β.cohomologyClass = α.cohomologyClass :=
    (TauCeti.FactorSet.exists_cohomologyClass_eq α.cohomologyClass).choose_spec
  have hα : ∀ γ : FactorSetTwoCocycle G₀ A₀,
      resCocycles₂ H γ.toCocycles₂ = (resFactorSet H γ).toCocycles₂ := fun γ ↦
    cocycles₂_ext fun h₁ h₂ ↦ by
      change γ.toCocycles₂ (h₁.1, h₂.1) = (resFactorSet H γ).toCocycles₂ (h₁, h₂)
      simp only [TauCeti.FactorSet.coe_toCocycles₂, resFactorSet_apply]
      rfl
  change H2π (Rep.ofMulDistribMulAction H A₀) (resCocycles₂ H β.toCocycles₂) = _
  rw [hα β, ← TauCeti.FactorSet.cohomologyClass_def, TauCeti.FactorSet.cohomologyClass_eq_iff]
  obtain ⟨x, hx⟩ := (TauCeti.FactorSet.cohomologyClass_eq_iff β α).1 hβ
  exact ⟨fun h ↦ x h.1, fun h₁ h₂ ↦ hx h₁.1 h₂.1⟩

end ResSecondCohomology

/-! ### Finite-Index Corestriction on `H¹` -/

section CorestrictionH1

variable (H : Subgroup G)

private noncomputable def cosetSection (q : G ⧸ H) : G := Quotient.out q

private theorem cosetSection_mk (q : G ⧸ H) :
    QuotientGroup.mk (s := H) (cosetSection H q) = q := Quotient.out_eq q

private theorem cosetSection_mul_mem (g : G) (q : G ⧸ H) :
    (cosetSection H (g • q))⁻¹ * (g * cosetSection H q) ∈ H := by
  have hq : QuotientGroup.mk (s := H) (cosetSection H (g • q)) =
      QuotientGroup.mk (s := H) (g * cosetSection H q) := by
    rw [cosetSection_mk]
    conv_lhs => rw [← cosetSection_mk H q]
    rfl
  exact QuotientGroup.eq.mp hq

private noncomputable def transversalCocycle (g : G) (q : G ⧸ H) : H :=
  ⟨(cosetSection H (g • q))⁻¹ * (g * cosetSection H q), cosetSection_mul_mem H g q⟩

private theorem cosetSection_mul_transversalCocycle (g : G) (q : G ⧸ H) :
    cosetSection H (g • q) * (transversalCocycle H g q : G) = g * cosetSection H q := by
  simp [transversalCocycle]

private theorem transversalCocycle_mul (g₁ g₂ : G) (q : G ⧸ H) :
    transversalCocycle H (g₁ * g₂) q =
      transversalCocycle H g₁ (g₂ • q) * transversalCocycle H g₂ q := by
  apply Subtype.ext
  change (cosetSection H ((g₁ * g₂) • q))⁻¹ * ((g₁ * g₂) * cosetSection H q) =
    ((cosetSection H (g₁ • (g₂ • q)))⁻¹ * (g₁ * cosetSection H (g₂ • q))) *
      ((cosetSection H (g₂ • q))⁻¹ * (g₂ * cosetSection H q))
  rw [mul_smul]; group

private theorem smul_finset_prod {ι : Type*} (s : Finset ι) (g : G) (f : ι → A) :
    g • ∏ i ∈ s, f i = ∏ i ∈ s, g • f i := by
  simpa only [MulDistribMulAction.toMulAut_apply, MulDistribMulAction.toMulEquiv_apply] using
    map_prod (MulDistribMulAction.toMulAut G A g) f s

variable [Finite (G ⧸ H)]

private noncomputable def coresCrossedHom (f : CrossedHom H A) : CrossedHom G A :=
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  { toFun g := ∏ q : G ⧸ H, cosetSection H (g • q) • f (transversalCocycle H g q)
    map_mul' g₁ g₂ := by
      have hstep :
          ∏ q : G ⧸ H, cosetSection H ((g₁ * g₂) • q) • f (transversalCocycle H (g₁ * g₂) q) =
          (∏ q : G ⧸ H, cosetSection H (g₁ • (g₂ • q)) • f (transversalCocycle H g₁ (g₂ • q))) *
          (∏ q : G ⧸ H, (g₁ * cosetSection H (g₂ • q)) • f (transversalCocycle H g₂ q)) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun q _ ↦ ?_
        rw [transversalCocycle_mul, f.map_mul, smul_mul', mul_smul]
        congr 1
        change cosetSection H (g₁ • (g₂ • q)) •
          ((transversalCocycle H g₁ (g₂ • q) : G) • f (transversalCocycle H g₂ q)) = _
        rw [← mul_smul, cosetSection_mul_transversalCocycle]
      rw [hstep]
      congr 1
      · exact Equiv.prod_comp (MulAction.toPerm g₂)
          (fun q ↦ cosetSection H (g₁ • q) • f (transversalCocycle H g₁ q))
      · rw [smul_finset_prod]
        refine Finset.prod_congr rfl fun q _ ↦ ?_
        rw [mul_smul] }

private theorem coresCrossedHom_apply (f : CrossedHom H A) (g : G) :
    let _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
    coresCrossedHom H f g = ∏ q : G ⧸ H, cosetSection H (g • q) • f (transversalCocycle H g q) :=
  rfl

private noncomputable def coresCrossedHomHom : CrossedHom H A →* CrossedHom G A where
  toFun := coresCrossedHom H
  map_one' := CrossedHom.ext fun g ↦ by
    let _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
    rw [coresCrossedHom_apply, CrossedHom.one_apply]; simp
  map_mul' f₁ f₂ := CrossedHom.ext fun g ↦ by
    let _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
    rw [CrossedHom.mul_apply, coresCrossedHom_apply, coresCrossedHom_apply, coresCrossedHom_apply]
    simp only [CrossedHom.mul_apply, smul_mul', Finset.prod_mul_distrib]

/-- Finite-index corestriction (transfer) homomorphism `H¹(H, A) →* H¹(G, A)`. -/
noncomputable def coresFirstCohomology : FirstCohomology H A →* FirstCohomology G A :=
  QuotientGroup.lift (principalCrossedHomSubgroup H A)
    (firstCohomologyMk.comp (coresCrossedHomHom H)) <| by
      intro f hf
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, firstCohomologyMk_eq_one_iff,
        mem_principalCrossedHomSubgroup_iff]
      rcases mem_principalCrossedHomSubgroup_iff.1 hf with ⟨a, ha⟩
      let _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
      refine ⟨∏ q : G ⧸ H, cosetSection H q • a, fun g ↦ ?_⟩
      change (g • ∏ q : G ⧸ H, cosetSection H q • a) / ∏ q : G ⧸ H, cosetSection H q • a =
        coresCrossedHom H f g
      rw [coresCrossedHom_apply]
      have hnum : g • ∏ q : G ⧸ H, cosetSection H q • a =
          ∏ q : G ⧸ H, (g * cosetSection H q) • a := by
        rw [smul_finset_prod]
        exact Finset.prod_congr rfl fun q _ ↦ (mul_smul _ _ _).symm
      have hden : ∏ q : G ⧸ H, cosetSection H q • a =
          ∏ q : G ⧸ H, cosetSection H (g • q) • a :=
        (Equiv.prod_comp (MulAction.toPerm g) (fun q ↦ cosetSection H q • a)).symm
      rw [hnum, hden, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun q _ ↦ ?_
      rw [← ha (transversalCocycle H g q), smul_div']
      change (g * cosetSection H q) • a / cosetSection H (g • q) • a =
        cosetSection H (g • q) • ((transversalCocycle H g q : G) • a) /
          cosetSection H (g • q) • a
      rw [← mul_smul, cosetSection_mul_transversalCocycle]

/-- For any finite-index subgroup `H ≤ G`, `cores ∘ res` raises every class in `H¹(G, A)` to the
power `H.index`. -/
theorem coresFirstCohomology_comp_resFirstCohomology (x : FirstCohomology G A) :
    coresFirstCohomology H (resFirstCohomology H x) = x ^ H.index := by
  induction x using QuotientGroup.induction_on with
  | H f =>
    change firstCohomologyMk (coresCrossedHom H (f.res H)) = firstCohomologyMk (f ^ H.index)
    rw [firstCohomologyMk_eq_iff, mem_principalCrossedHomSubgroup_iff]
    let _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
    refine ⟨∏ q : G ⧸ H, f (cosetSection H q), fun g ↦ ?_⟩
    have hcard : Fintype.card (G ⧸ H) = H.index := by
      rw [← Nat.card_eq_fintype_card, Subgroup.index_eq_card]
    have hterm : ∀ q : G ⧸ H,
        cosetSection H (g • q) • f (transversalCocycle H g q : G) =
          f g * (g • f (cosetSection H q)) / f (cosetSection H (g • q)) := by
      intro q
      have h1 := congrArg f (cosetSection_mul_transversalCocycle H g q)
      rw [f.map_mul, f.map_mul] at h1
      rw [eq_div_iff_mul_eq', mul_comm _ (f (cosetSection H (g • q)))]
      exact h1
    have hprod : coresCrossedHom H (f.res H) g =
        f g ^ H.index * (g • ∏ q : G ⧸ H, f (cosetSection H q)) /
          ∏ q : G ⧸ H, f (cosetSection H q) := by
      rw [coresCrossedHom_apply]
      calc
        ∏ q : G ⧸ H, cosetSection H (g • q) • f.res H (transversalCocycle H g q)
            = ∏ q : G ⧸ H, (f g * (g • f (cosetSection H q)) / f (cosetSection H (g • q))) :=
              Finset.prod_congr rfl fun q _ ↦ hterm q
        _ = (∏ _ : G ⧸ H, f g) * (∏ q : G ⧸ H, g • f (cosetSection H q)) /
              ∏ q : G ⧸ H, f (cosetSection H (g • q)) := by
              rw [Finset.prod_div_distrib, Finset.prod_mul_distrib]
        _ = f g ^ H.index * (g • ∏ q : G ⧸ H, f (cosetSection H q)) /
              ∏ q : G ⧸ H, f (cosetSection H q) := by
              rw [Finset.prod_const, Finset.card_univ, hcard, smul_finset_prod]
              congr 1
              exact Equiv.prod_comp (MulAction.toPerm g) (fun q ↦ f (cosetSection H q))
    rw [CrossedHom.div_apply, CrossedHom.pow_apply, hprod, mul_div_assoc, mul_div_cancel_left]

end CorestrictionH1

/-! ### Finite-Group Averaging and Annihilation on `H¹` and `H²` -/

/-- **Finite-group annihilation of `H¹`**: if `G` is finite, every class `x : FirstCohomology G A`
satisfies `x ^ Nat.card G = 1`. -/
theorem card_pow_firstCohomology_eq_one [Finite G] (x : FirstCohomology G A) :
    x ^ Nat.card G = 1 := by
  induction x using QuotientGroup.induction_on with
  | H f =>
    change firstCohomologyMk (f ^ Nat.card G) = 1
    rw [firstCohomologyMk_eq_one_iff, mem_principalCrossedHomSubgroup_iff]
    let _ : Fintype G := Fintype.ofFinite G
    let b : A := ∏ h : G, f h
    refine ⟨b⁻¹, fun g ↦ ?_⟩
    have hexpand : b = f g ^ Nat.card G * g • b := by
      calc
        b = ∏ h : G, f (g * h) := (Equiv.prod_comp (Equiv.mulLeft g) (fun h ↦ f h)).symm
        _ = ∏ h : G, (f g * g • f h) := Finset.prod_congr rfl fun h _ ↦ f.map_mul g h
        _ = (∏ _ : G, f g) * (∏ h : G, g • f h) := Finset.prod_mul_distrib
        _ = f g ^ Nat.card G * g • b := by
          rw [Finset.prod_const, Finset.card_univ, Nat.card_eq_fintype_card, smul_finset_prod]
    rw [CrossedHom.pow_apply, smul_inv', div_inv_eq_mul, mul_comm, ← div_eq_mul_inv]
    exact (eq_div_iff_mul_eq'.mpr hexpand.symm).symm

/-- **Target-group annihilation of `H¹`**: if `A` is finite, every class `x : FirstCohomology G A`
satisfies `x ^ Nat.card A = 1`. -/
theorem card_target_pow_firstCohomology_eq_one [Finite A] (x : FirstCohomology G A) :
    x ^ Nat.card A = 1 := by
  induction x using QuotientGroup.induction_on with
  | H f =>
    change firstCohomologyMk (f ^ Nat.card A) = 1
    let _ : Fintype A := Fintype.ofFinite A
    have hf : f ^ Nat.card A = 1 := CrossedHom.ext fun g ↦ by
      rw [CrossedHom.pow_apply, CrossedHom.one_apply, Nat.card_eq_fintype_card, pow_card_eq_one]
    rw [hf, map_one]

/-- **Universe-polymorphic averaging on normalized `2`-cocycles**: for any finite group `G` and
factor set `α`, `p ↦ α p ^ Nat.card G` is a multiplicative `2`-coboundary. -/
theorem isMulCoboundary₂_pow_card [Finite G] (α : FactorSetTwoCocycle G A) :
    IsMulCoboundary₂ (fun p : G × G ↦ α p ^ Nat.card G) := by
  let _ : Fintype G := Fintype.ofFinite G
  let c : G → A := fun g ↦ ∏ k : G, α (g, k)
  refine ⟨c, fun g h ↦ ?_⟩
  have hprod : c (g * h) * α (g, h) ^ Nat.card G = g • c h * c g := by
    calc
      c (g * h) * α (g, h) ^ Nat.card G
          = (∏ k : G, α (g * h, k)) * (∏ _ : G, α (g, h)) := by
            rw [Finset.prod_const, Finset.card_univ, Nat.card_eq_fintype_card]
      _ = ∏ k : G, (α (g * h, k) * α (g, h)) := Finset.prod_mul_distrib.symm
      _ = ∏ k : G, (g • α (h, k) * α (g, h * k)) :=
            Finset.prod_congr rfl fun k _ ↦ α.isMulCocycle₂ g h k
      _ = (∏ k : G, g • α (h, k)) * (∏ k : G, α (g, h * k)) := Finset.prod_mul_distrib
      _ = g • c h * c g := by
        rw [smul_finset_prod]
        congr 1
        exact Equiv.prod_comp (Equiv.mulLeft h) (fun k ↦ α (g, k))
  rw [div_mul_eq_mul_div, div_eq_iff_eq_mul, mul_comm (α (g, h) ^ Nat.card G)]
  exact hprod.symm

/-- **Finite-group annihilation of `H²`**: if `G` is finite, every class `x : SecondCohomology G A`
satisfies `Nat.card G • x = 0`. -/
theorem card_nsmul_secondCohomology_eq_zero {G₀ A₀ : Type} [Group G₀] [CommGroup A₀]
    [MulDistribMulAction G₀ A₀] [Finite G₀] (x : SecondCohomology G₀ A₀) :
    Nat.card G₀ • x = 0 := by
  obtain ⟨α, rfl⟩ := TauCeti.FactorSet.exists_cohomologyClass_eq x
  exact (α.nsmul_cohomologyClass_eq_zero_iff (Nat.card G₀)).2 (isMulCoboundary₂_pow_card α)

/-- **Target-group annihilation of `H²`**: if `A` is finite, every class `x : SecondCohomology G A`
satisfies `Nat.card A • x = 0`. -/
theorem card_target_nsmul_secondCohomology_eq_zero {G₀ A₀ : Type} [Group G₀] [CommGroup A₀]
    [MulDistribMulAction G₀ A₀] [Finite A₀] (x : SecondCohomology G₀ A₀) :
    Nat.card A₀ • x = 0 := by
  obtain ⟨α, rfl⟩ := TauCeti.FactorSet.exists_cohomologyClass_eq x
  rw [α.nsmul_cohomologyClass_eq_zero_iff]
  let _ : Fintype A₀ := Fintype.ofFinite A₀
  refine ⟨fun _ ↦ 1, fun g h ↦ ?_⟩
  dsimp only
  rw [Nat.card_eq_fintype_card, pow_card_eq_one]
  simp

end RestrictionCorestriction

/-! ## Section 4: Abelian-Kernel Schur–Zassenhaus Theorem -/

section SchurZassenhaus

variable {G : Type u} {A : Type v} [Group G] [CommGroup A] [MulDistribMulAction G A]

/-- If `G` and `A` are finite of coprime orders, then `H¹(G, A)` is trivial. -/
theorem firstCohomology_subsingleton_of_coprime [Finite G] [Finite A]
    (hcop : Nat.Coprime (Nat.card A) (Nat.card G)) :
    Subsingleton (FirstCohomology G A) := by
  refine ⟨fun x y ↦ ?_⟩
  suffices ∀ z : FirstCohomology G A, z = 1 by rw [this x, this y]
  intro z
  have hbez : (1 : ℤ) = (Nat.card A : ℤ) * Nat.gcdA (Nat.card A) (Nat.card G) +
      (Nat.card G : ℤ) * Nat.gcdB (Nat.card A) (Nat.card G) := by
    have h := Nat.gcd_eq_gcd_ab (Nat.card A) (Nat.card G)
    rwa [hcop.gcd_eq_one, Nat.cast_one] at h
  have hA : z ^ (Nat.card A : ℤ) = 1 := by
    rw [zpow_natCast, card_target_pow_firstCohomology_eq_one]
  have hG : z ^ (Nat.card G : ℤ) = 1 := by
    rw [zpow_natCast, card_pow_firstCohomology_eq_one]
  calc
    z = z ^ (1 : ℤ) := (zpow_one z).symm
    _ = z ^ ((Nat.card A : ℤ) * Nat.gcdA (Nat.card A) (Nat.card G) +
          (Nat.card G : ℤ) * Nat.gcdB (Nat.card A) (Nat.card G)) := by rw [← hbez]
    _ = (z ^ (Nat.card A : ℤ)) ^ Nat.gcdA (Nat.card A) (Nat.card G) *
          (z ^ (Nat.card G : ℤ)) ^ Nat.gcdB (Nat.card A) (Nat.card G) := by
            rw [zpow_add, zpow_mul, zpow_mul]
    _ = 1 := by rw [hA, hG, one_zpow, one_zpow, mul_one]

/-- Universe-polymorphic vanishing of normalized `2`-cocycles in the coprime case: every factor
set `α` is a multiplicative `2`-coboundary when `gcd(|A|, |G|) = 1`. -/
theorem isMulCoboundary₂_of_coprime [Finite G] [Finite A]
    (hcop : Nat.Coprime (Nat.card A) (Nat.card G)) (α : FactorSetTwoCocycle G A) :
    IsMulCoboundary₂ (⇑α) := by
  obtain ⟨c, hc⟩ := isMulCoboundary₂_pow_card α
  let _ : Fintype A := Fintype.ofFinite A
  let u : ℤ := Nat.gcdA (Nat.card A) (Nat.card G)
  let v : ℤ := Nat.gcdB (Nat.card A) (Nat.card G)
  have hbez : (1 : ℤ) = (Nat.card A : ℤ) * u + (Nat.card G : ℤ) * v := by
    have h := Nat.gcd_eq_gcd_ab (Nat.card A) (Nat.card G)
    rwa [hcop.gcd_eq_one, Nat.cast_one] at h
  refine ⟨fun g ↦ c g ^ v, fun g h ↦ ?_⟩
  have hA : α (g, h) ^ (Nat.card A : ℤ) = 1 := by
    rw [zpow_natCast, Nat.card_eq_fintype_card, pow_card_eq_one]
  calc
    g • (c h ^ v) / (c (g * h) ^ v) * (c g ^ v)
        = (g • c h / c (g * h) * c g) ^ v := by rw [mul_zpow, div_zpow, smul_zpow']
    _ = (α (g, h) ^ (Nat.card G : ℤ)) ^ v := by rw [hc g h, zpow_natCast]
    _ = (α (g, h) ^ (Nat.card A : ℤ)) ^ u * (α (g, h) ^ (Nat.card G : ℤ)) ^ v := by
          rw [hA, one_zpow, one_mul]
    _ = α (g, h) ^ ((Nat.card A : ℤ) * u + (Nat.card G : ℤ) * v) := by
          rw [zpow_add, zpow_mul, zpow_mul]
    _ = α (g, h) := by rw [← hbez, zpow_one]

/-- If `G` and `A` are finite of coprime orders, then `H²(G, A)` is trivial. -/
theorem secondCohomology_subsingleton_of_coprime {G₀ A₀ : Type} [Group G₀] [CommGroup A₀]
    [MulDistribMulAction G₀ A₀] [Finite G₀] [Finite A₀]
    (hcop : Nat.Coprime (Nat.card A₀) (Nat.card G₀)) :
    Subsingleton (SecondCohomology G₀ A₀) := by
  refine ⟨fun x y ↦ ?_⟩
  suffices ∀ z : SecondCohomology G₀ A₀, z = 0 by rw [this x, this y]
  intro z
  obtain ⟨α, rfl⟩ := TauCeti.FactorSet.exists_cohomologyClass_eq z
  exact (TauCeti.FactorSet.cohomologyClass_eq_zero_iff α).2 (isMulCoboundary₂_of_coprime hcop α)

private theorem factorSet_nonempty_splitting_of_isMulCoboundary₂
    (α : FactorSetTwoCocycle G A) (h : IsMulCoboundary₂ (⇑α)) :
    Nonempty α.groupExtension.Splitting := by
  rcases h with ⟨y, hy⟩
  have hy₁ : y 1 = 1 := by simpa using hy 1 1
  refine ⟨GroupExtension.Splitting.mk
    { toFun g := ⟨(y g)⁻¹, g⟩
      map_one' := by
        ext
        · simp [hy₁]
        · rfl
      map_mul' g h := by
        ext
        · simp only [TauCeti.FactorSet.Extension.mul_left, ← hy g h, smul_inv']
          rw [eq_comm, ← div_eq_one]
          simp [div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm]
        · rfl } (fun g ↦ by simp)⟩

end SchurZassenhaus

private theorem isConj_of_equiv {A : Type u} {E₁ : Type v} {E₂ : Type w} {G : Type*}
    [Group A] [Group E₁] [Group E₂] [Group G]
    {S₁ : GroupExtension A E₁ G} {S₂ : GroupExtension A E₂ G}
    (e : S₁.Equiv S₂) {s₁ s₂ : S₁.Splitting} (h : S₁.IsConj s₁ s₂) :
    S₂.IsConj (transportSplitting e s₁) (transportSplitting e s₂) := by
  rcases h with ⟨a, ha⟩
  refine ⟨a, funext fun g ↦ ?_⟩
  have hg := congrArg e (congrFun ha g)
  change e (s₁ g) = S₂.inl a * e (s₂ g) * (S₂.inl a)⁻¹
  simpa only [map_mul, map_inv, GroupExtension.Equiv.map_inl] using hg

/-- **Abelian-kernel Schur–Zassenhaus theorem**: any extension `1 → A → E → G → 1` of a finite
group `G` by a finite abelian kernel `A` of coprime order splits, and any two splittings are
`A`-conjugate. -/
theorem schurZassenhaus_abelianKernel_splits {A : Type u} {E : Type v} {G : Type w}
    [CommGroup A] [Group E] [Group G] [Finite A] [Finite G]
    (S : GroupExtension A E G) (hcop : Nat.Coprime (Nat.card A) (Nat.card G)) :
    Nonempty S.Splitting ∧ ∀ s₁ s₂ : S.Splitting, S.IsConj s₁ s₂ := by
  let σ₀ := TauCeti.GroupExtension.normalizeSection S.surjInvRightHom
  let hσ₀ : σ₀ 1 = 1 := TauCeti.GroupExtension.normalizeSection_one S.surjInvRightHom
  let _ : MulDistribMulAction G A :=
    MulDistribMulAction.compHom A (TauCeti.GroupExtension.conjActOfSection σ₀)
  have hact : TauCeti.GroupExtension.InducesAction S := by
    rw [TauCeti.GroupExtension.inducesAction_iff_conjActOfSection_eq σ₀]
    ext g a; rfl
  constructor
  · let α : FactorSetTwoCocycle G A := TauCeti.GroupExtension.factorSet σ₀ hσ₀ hact
    exact nonempty_splitting_of_equiv
      (TauCeti.GroupExtension.factorSetToGroupExtensionEquiv σ₀ hσ₀ hact)
      (factorSet_nonempty_splitting_of_isMulCoboundary₂ α (isMulCoboundary₂_of_coprime hcop α))
  · intro s₁ s₂
    let S₀ := SemidirectProduct.toGroupExtension (MulDistribMulAction.toMulAut G A)
    have hconj : s₂.conjAct = MulDistribMulAction.toMulAut G A := by
      have h1 : s₂.conjAct = TauCeti.GroupExtension.conjActOfSection s₂.toSection := by
        ext g a
        simp [GroupExtension.Splitting.conjAct, TauCeti.GroupExtension.conjActOfSection_apply]
      rw [h1, TauCeti.GroupExtension.conjActOfSection_eq s₂.toSection σ₀]
      ext g a; rfl
    let e : S₀.Equiv S :=
      GroupExtension.Equiv.ofMonoidHom
        { toFun x := S.inl x.left * s₂ x.right
          map_one' := by simp
          map_mul' x y := by
            have hcomm : s₂ x.right * S.inl y.left = S.inl (x.right • y.left) * s₂ x.right := by
              have h := S.inl_conjAct_comm (e := s₂ x.right) (n := y.left)
              have hsmul : S.conjAct (s₂ x.right) y.left = x.right • y.left := by
                have hc := DFunLike.congr_fun (DFunLike.congr_fun hconj x.right) y.left
                simpa [GroupExtension.Splitting.conjAct, MulDistribMulAction.toMulAut_apply]
                  using hc
              rw [hsmul] at h
              rw [h, inv_mul_cancel_right]
            simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, map_mul,
              MulDistribMulAction.toMulAut_apply, MulDistribMulAction.toMulEquiv_apply]
            calc
              S.inl x.left * S.inl (x.right • y.left) * (s₂ x.right * s₂ y.right)
                  = S.inl x.left * (S.inl (x.right • y.left) * s₂ x.right) * s₂ y.right := by group
              _ = S.inl x.left * (s₂ x.right * S.inl y.left) * s₂ y.right := by rw [← hcomm]
              _ = S.inl x.left * s₂ x.right * (S.inl y.left * s₂ y.right) := by group }
        (by ext a; simp [S₀, SemidirectProduct.toGroupExtension_inl])
        (by
          ext ⟨a, g⟩
          simp [S₀, SemidirectProduct.toGroupExtension_rightHom,
            SemidirectProduct.rightHom_eq_right])
    let t₁ : S₀.Splitting := transportSplitting e.symm s₁
    let t₂ : S₀.Splitting := transportSplitting e.symm s₂
    have _ : Subsingleton (FirstCohomology G A) := firstCohomology_subsingleton_of_coprime hcop
    have hsub : Subsingleton S₀.ConjClasses :=
      (firstCohomologyEquivComplementConjClasses G A).symm.subsingleton
    have htconj : S₀.IsConj t₁ t₂ :=
      Quotient.exact (hsub.elim (Quotient.mk _ t₁) (Quotient.mk _ t₂))
    have hres := isConj_of_equiv e htconj
    have heq : ∀ s : S.Splitting, transportSplitting e (transportSplitting e.symm s) = s := by
      intro s
      exact DFunLike.ext _ _ fun g ↦ e.toMulEquiv.apply_symm_apply (s g)
    simpa only [t₁, t₂, heq] using hres

/-! ## Section 5: Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private def zmod2InversionHom :
    Multiplicative (ZMod 2) →* MulAut (Multiplicative (ZMod 3)) where
  toFun g := if g.toAdd = 0 then 1 else MulEquiv.inv (Multiplicative (ZMod 3))
  map_one' := by simp
  map_mul' g₁ g₂ := by
    ext a
    fin_cases g₁ <;> fin_cases g₂ <;> fin_cases a <;> decide

/-- The inversion action of `Multiplicative (ZMod 2)` on `Multiplicative (ZMod 3)`, where the
non-identity element acts by inversion. -/
@[instance_reducible]
def zmod2InversionAction :
    MulDistribMulAction (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)) :=
  MulDistribMulAction.compHom (Multiplicative (ZMod 3)) zmod2InversionHom

/-- Positive coprime witness: under the inversion action of `ℤ/2ℤ` on `ℤ/3ℤ`, there exists a
nontrivial crossed homomorphism. -/
theorem zmod2InversionAction_nontrivial_crossedHom :
    Nontrivial
      (@CrossedHom (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)) _ _
        zmod2InversionAction) := by
  let _ := zmod2InversionAction
  refine ⟨⟨principalCrossedHom (Multiplicative.ofAdd (1 : ZMod 3)), 1, ?_⟩⟩
  intro h
  have h1 := DFunLike.congr_fun h (Multiplicative.ofAdd (1 : ZMod 2))
  simp only [principalCrossedHom_apply, CrossedHom.one_apply] at h1
  have hval : (Multiplicative.ofAdd (1 : ZMod 2)) • (Multiplicative.ofAdd (1 : ZMod 3)) =
      (Multiplicative.ofAdd (1 : ZMod 3))⁻¹ := by
    change zmod2InversionHom (Multiplicative.ofAdd (1 : ZMod 2))
      (Multiplicative.ofAdd (1 : ZMod 3)) = _
    simp [zmod2InversionHom]
  rw [hval] at h1
  exact absurd h1 (by decide)

/-- Positive coprime witness: `H¹(ℤ/2ℤ, ℤ/3ℤ)` vanishes under the inversion action. -/
theorem zmod2InversionAction_firstCohomology_subsingleton :
    Subsingleton
      (@FirstCohomology (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)) _ _
        zmod2InversionAction) := by
  let _ := zmod2InversionAction
  apply firstCohomology_subsingleton_of_coprime
  simp only [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  decide

/-- Positive coprime witness: `H²(ℤ/2ℤ, ℤ/3ℤ)` vanishes under the inversion action. -/
theorem zmod2InversionAction_secondCohomology_subsingleton :
    Subsingleton
      (@SecondCohomology (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)) _ _
        zmod2InversionAction) := by
  let _ := zmod2InversionAction
  apply secondCohomology_subsingleton_of_coprime
  simp only [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  decide

private def zmod2ToZMod4Hom : Multiplicative (ZMod 2) →* Multiplicative (ZMod 4) :=
  AddMonoidHom.toMultiplicative
    { toFun x := (2 : ZMod 4) * ZMod.cast x
      map_zero' := by simp
      map_add' x y := by fin_cases x <;> fin_cases y <;> decide }

private def zmod4ToZMod2Hom : Multiplicative (ZMod 4) →* Multiplicative (ZMod 2) :=
  AddMonoidHom.toMultiplicative (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2))

/-- The canonical non-split central extension `1 → ℤ/2ℤ → ℤ/4ℤ → ℤ/2ℤ → 1` (written
multiplicatively). -/
def zmod4NonSplitExtension :
    GroupExtension (Multiplicative (ZMod 2)) (Multiplicative (ZMod 4))
      (Multiplicative (ZMod 2)) where
  inl := zmod2ToZMod4Hom
  inl_injective x y h := by
    fin_cases x <;> fin_cases y
    · rfl
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · rfl
  range_inl_eq_ker_rightHom := by
    ext x
    rw [MonoidHom.mem_range, MonoidHom.mem_ker]
    fin_cases x
    · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨Multiplicative.ofAdd 0, by decide⟩⟩
    · refine ⟨?_, fun h ↦ absurd h (by decide)⟩
      rintro ⟨y, hy⟩; fin_cases y <;> exact absurd hy (by decide)
    · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨Multiplicative.ofAdd 1, by decide⟩⟩
    · refine ⟨?_, fun h ↦ absurd h (by decide)⟩
      rintro ⟨y, hy⟩; fin_cases y <;> exact absurd hy (by decide)
  rightHom := zmod4ToZMod2Hom
  rightHom_surjective y := by
    fin_cases y
    · exact ⟨Multiplicative.ofAdd 0, by decide⟩
    · exact ⟨Multiplicative.ofAdd 1, by decide⟩

/-- The extension `1 → ℤ/2ℤ → ℤ/4ℤ → ℤ/2ℤ → 1` has no splitting. -/
theorem zmod4NonSplitExtension_isEmpty_splitting : IsEmpty zmod4NonSplitExtension.Splitting := by
  refine ⟨fun s ↦ ?_⟩
  have h1 : s (Multiplicative.ofAdd (1 : ZMod 2)) ^ 2 = 1 := by
    rw [← map_pow]
    have hsq : (Multiplicative.ofAdd (1 : ZMod 2)) ^ 2 = 1 := by decide
    rw [hsq, map_one]
  have hr : zmod4ToZMod2Hom (s (Multiplicative.ofAdd (1 : ZMod 2))) =
      Multiplicative.ofAdd (1 : ZMod 2) :=
    s.rightHom_splitting (Multiplicative.ofAdd (1 : ZMod 2))
  generalize hx : s (Multiplicative.ofAdd (1 : ZMod 2)) = x at h1 hr
  fin_cases x
  · exact absurd hr (by decide)
  · exact absurd h1 (by decide)
  · exact absurd hr (by decide)
  · exact absurd h1 (by decide)

/-- Sharpness witness: when coprimality fails (`G = A = ℤ/2ℤ` with trivial action), `H¹(ℤ/2ℤ, ℤ/2ℤ)`
is nontrivial. -/
theorem zmod2_trivial_firstCohomology_nontrivial :
    Nontrivial
      (@FirstCohomology (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) _ _
        (TauCeti.trivialMulDistribMulAction _ _)) := by
  let _ := TauCeti.trivialMulDistribMulAction (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))
  let e := firstCohomologyMulEquivMonoidHomOfTrivial
    (G := Multiplicative (ZMod 2)) (A := Multiplicative (ZMod 2))
    (fun g a ↦ TauCeti.trivialMulDistribMulAction_smul g a)
  refine ⟨⟨e.symm (MonoidHom.id _), e.symm 1, fun h ↦ ?_⟩⟩
  have h1 := congrArg e h
  rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply] at h1
  have hval := DFunLike.congr_fun h1 (Multiplicative.ofAdd (1 : ZMod 2))
  exact absurd hval (by decide)

/-- Sharpness witness: when coprimality fails (`G = A = ℤ/2ℤ` with trivial action), `H²(ℤ/2ℤ, ℤ/2ℤ)`
is nontrivial, witnessed by the non-split extension `1 → ℤ/2ℤ → ℤ/4ℤ → ℤ/2ℤ → 1`. -/
theorem zmod2_trivial_secondCohomology_nontrivial :
    Nontrivial
      (@SecondCohomology (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) _ _
        (TauCeti.trivialMulDistribMulAction _ _)) := by
  let _ := TauCeti.trivialMulDistribMulAction (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))
  have hact : TauCeti.GroupExtension.InducesAction zmod4NonSplitExtension := by
    rw [TauCeti.GroupExtension.inducesAction_iff]
    intro e m
    apply zmod4NonSplitExtension.inl_injective
    rw [GroupExtension.inl_conjAct_comm, TauCeti.trivialMulDistribMulAction_smul,
      mul_comm e, mul_inv_cancel_right]
  let X : AbelianExtension (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) :=
    ⟨Multiplicative (ZMod 4), zmod4NonSplitExtension, hact⟩
  refine ⟨⟨(secondCohomologyEquivAbelianExtensions _ _).symm (Quotient.mk _ X), 0, ?_⟩⟩
  intro h0
  rw [secondCohomologyEquivAbelianExtensions_symm_eq_zero_iff_splitting] at h0
  exact zmod4NonSplitExtension_isEmpty_splitting.elim h0.some

end Witnesses

end GroupTheory.InverseWreathCohom
