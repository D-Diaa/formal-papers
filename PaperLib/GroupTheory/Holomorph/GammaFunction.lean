module

public import PaperLib.Algebra.SkewBrace.Right
public import PaperLib.GroupTheory.Holomorph.RightHolomorph

/-!
# Gamma Functions, Induced Circle Groups, and Skew Right Braces

Let $G$ be a group. A map $\gamma : G \to \mathrm{Aut}(G)$ satisfies `Holomorph.IsGammaFunEq γ` if
$\gamma((\gamma h)(g) \cdot h) = \gamma h \circ \gamma g$ for all $g, h \in G$, i.e., $\gamma$
is an anti-homomorphism on `Holomorph.gammaCircleOp γ g h := (γ h) g * h` (matching the
left-composition convention of `MulAut G` and `Equiv.Perm G`, dual to the right-composition
convention in Campedel--Caranti--Del Corso and Caranti--Stefanello). Under standard Lean axioms,
gamma functions correspond bijectively to regular subgroups `N ≤ Holomorph.rightHolomorph G`
(`MulAction.IsRegular N G`) and induce the circle group `GammaCircleGroup γ` and skew right brace
`GammaSkewRightBrace γ`.

This module develops:
1. Subgroup restriction (`Subgroup.MulAutRestrict`), finite invariance, and relative gamma
   functions (`Holomorph.IsRelativeGammaFun`) on $A \le G$.
2. Induced circle groups `GammaCircleGroup`, skew right braces `GammaSkewRightBrace`, the
   regular-subgroup correspondence `Holomorph.regularSubgroupEquivGammaFun`, the isomorphism
   `GammaCircleGroup.mulEquivRegularSubgroup`, the coset bijection
   `GammaCircleGroup.leftCosetEquiv`, and the subgroup complement
   `Holomorph.isComplement'_regularSubgroup_autSubgroup`.
3. Conjugation by automorphisms (`Holomorph.conjGamma`, `GammaCircleGroup.conjMulEquiv`,
   `GammaSkewRightBrace.conjEquiv`) and inversion duality (`Holomorph.invGamma`,
   `GammaCircleGroup.invMulEquiv`).

## Main declarations

- `Subgroup.MulAutRestrict`, `Subgroup.map_eq_of_mem_of_finite`.
- `Holomorph.gammaCircleOp`, `Holomorph.IsGammaFunEq`, `Holomorph.IsRelativeGammaFun`,
  `Holomorph.IsRelativeGammaFun.restrictOfMapEq`, `Holomorph.IsRelativeGammaFun.restrict`.
- `GammaCircleGroup`, `GammaCircleGroup.instGroup`, `GammaCircleGroup.gammaHom`,
  `GammaCircleGroup.toPermHom`, `GammaCircleGroup.mulEquivRegularSubgroup`,
  `GammaCircleGroup.leftCosetEquiv`.
- `GammaSkewRightBrace`, `GammaSkewRightBrace.instAddGroup`, `GammaSkewRightBrace.instGroup`,
  `GammaSkewRightBrace.instSkewRightBrace`, `GammaSkewRightBrace.toCircleMulEquiv`,
  `GammaSkewRightBrace.val_gammaFun`, `GammaSkewRightBrace.isTrivial_iff`.
- `Holomorph.gammaOfRegularSubgroup`, `Holomorph.regularSubgroupOfGamma`,
  `Holomorph.regularSubgroupOfGamma_isRegular`, `Holomorph.regularSubgroupEquivGammaFun`,
  `Holomorph.map_rightHolomorphMulEquiv_symm_regularSubgroup`,
  `Holomorph.autSubgroupRightHolomorph`, `Holomorph.isComplement'_regularSubgroup_autSubgroup`.
- `Holomorph.conjGamma`, `GammaCircleGroup.conjMulEquiv`, `GammaSkewRightBrace.conjEquiv`,
  `Holomorph.invGamma`, `GammaCircleGroup.invMulEquiv`,
  `Holomorph.regularSubgroupOfGamma_conjGamma`, `Holomorph.regularSubgroupOfGamma_invGamma`.
-/

public section

/-! ### 1. Subgroup automorphism restriction and relative gamma functions -/

namespace Subgroup

variable {G : Type*} [Group G]

/-- Restrict an automorphism `α : MulAut G` along an invariant subgroup `A ≤ G` satisfying
`A.map (α : G →* G) = A`. -/
def MulAutRestrict (A : Subgroup G) (α : MulAut G) (hA : A.map (α : G →* G) = A) :
    MulAut A :=
  TauCeti.Subgroup.congrOfMapEq α hA

/-- Definitional unfolding of `Subgroup.MulAutRestrict`. -/
theorem mulAutRestrict_def (A : Subgroup G) (α : MulAut G) (hA : A.map (α : G →* G) = A) :
    A.MulAutRestrict α hA = TauCeti.Subgroup.congrOfMapEq α hA := by rfl

/-- Evaluation of `Subgroup.MulAutRestrict` coerced to `G`. -/
@[simp, grind =]
theorem coe_mulAutRestrict_apply (A : Subgroup G) (α : MulAut G)
    (hA : A.map (α : G →* G) = A) (a : A) :
    (A.MulAutRestrict α hA a : G) = α a.1 :=
  TauCeti.Subgroup.coe_congrOfMapEq_apply α hA a

/-- Evaluation of `(Subgroup.MulAutRestrict _ _ _).symm` coerced to `G`. -/
@[simp, grind =]
theorem coe_mulAutRestrict_symm_apply (A : Subgroup G) (α : MulAut G)
    (hA : A.map (α : G →* G) = A) (a : A) :
    ((A.MulAutRestrict α hA).symm a : G) = α.symm a.1 :=
  TauCeti.Subgroup.coe_congrOfMapEq_symm_apply α hA a

/-- On a finite subgroup `A ≤ G`, setwise forward invariance `∀ a : A, α a.1 ∈ A` under an
automorphism `α : MulAut G` implies `A.map (α : G →* G) = A`. -/
theorem map_eq_of_mem_of_finite (A : Subgroup G) [Finite A] (α : MulAut G)
    (hA : ∀ a : A, α a.1 ∈ A) : A.map (α : G →* G) = A := by
  let f : A → A := fun a ↦ ⟨α a.1, hA a⟩
  have hfinj : Function.Injective f := fun _ _ h ↦
    Subtype.ext (α.injective (congrArg Subtype.val h))
  have hfsurj : Function.Surjective f := Finite.surjective_of_injective hfinj
  ext x
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨a, ha, rfl⟩; exact hA ⟨a, ha⟩
  · obtain ⟨a, ha⟩ := hfsurj ⟨x, hx⟩; exact ⟨a.1, a.2, congrArg Subtype.val ha⟩

end Subgroup

namespace Holomorph

open SkewBrace

section GammaDefs

variable {G : Type*} [Group G]

/-- Circle binary operation `g ∘ h = (γ h) g * h` induced by `γ : G → MulAut G`. -/
def gammaCircleOp (γ : G → MulAut G) (g h : G) : G := (γ h) g * h

/-- Definitional unfolding of `Holomorph.gammaCircleOp`. -/
theorem gammaCircleOp_def (γ : G → MulAut G) :
    gammaCircleOp γ = fun g h ↦ (γ h) g * h := by rfl

/-- Evaluation of `Holomorph.gammaCircleOp`. -/
@[simp, grind =] theorem gammaCircleOp_apply (γ : G → MulAut G) (g h : G) :
    gammaCircleOp γ g h = (γ h) g * h := by rfl

/-- Functional equation for a gamma function `γ : G → MulAut G`:
`γ ((γ h) g * h) = γ h * γ g` for all `g, h : G`. -/
def IsGammaFunEq (γ : G → MulAut G) : Prop := ∀ g h : G, γ ((γ h) g * h) = γ h * γ g

/-- Definitional unfolding of `Holomorph.IsGammaFunEq`. -/
theorem isGammaFunEq_def (γ : G → MulAut G) :
    IsGammaFunEq γ = ∀ g h : G, γ ((γ h) g * h) = γ h * γ g := by rfl

/-- Characterization of `Holomorph.IsGammaFunEq`. -/
@[simp, grind =] theorem isGammaFunEq_iff (γ : G → MulAut G) :
    IsGammaFunEq γ ↔ ∀ g h : G, γ ((γ h) g * h) = γ h * γ g := Iff.rfl

/-- Any function satisfying `Holomorph.IsGammaFunEq` maps `1` to `1`. -/
theorem IsGammaFunEq.map_one {γ : G → MulAut G} (hγ : IsGammaFunEq γ) : γ 1 = 1 := by
  have h := congrArg (· * (γ 1)⁻¹) (hγ 1 1); simpa using h.symm

/-- Relative gamma function condition on a subgroup `A ≤ G`: `A` is forward-invariant under
`γ(A)` and `γ` satisfies the gamma functional equation on `A`. -/
def IsRelativeGammaFun (A : Subgroup G) (γ : A → MulAut G) : Prop :=
  (∀ a b : A, γ b a.1 ∈ A) ∧
    ∀ (a b : A) (hmem : (γ b a.1 * b.1) ∈ A), γ ⟨(γ b a.1 * b.1), hmem⟩ = γ b * γ a

/-- Definitional unfolding of `Holomorph.IsRelativeGammaFun`. -/
theorem isRelativeGammaFun_def (A : Subgroup G) (γ : A → MulAut G) :
    IsRelativeGammaFun A γ =
      ((∀ a b : A, γ b a.1 ∈ A) ∧
        ∀ (a b : A) (hmem : (γ b a.1 * b.1) ∈ A), γ ⟨(γ b a.1 * b.1), hmem⟩ = γ b * γ a) := by
  rfl

/-- Characterization of `Holomorph.IsRelativeGammaFun`. -/
@[simp, grind =]
theorem isRelativeGammaFun_iff (A : Subgroup G) (γ : A → MulAut G) :
    IsRelativeGammaFun A γ ↔
      (∀ a b : A, γ b a.1 ∈ A) ∧
        ∀ (a b : A) (hmem : (γ b a.1 * b.1) ∈ A), γ ⟨(γ b a.1 * b.1), hmem⟩ = γ b * γ a :=
  Iff.rfl

namespace IsRelativeGammaFun

/-- Restriction of `γ : A → MulAut G` to `A → MulAut A` given `A.map (γ b : G →* G) = A`. -/
def restrictOfMapEq (A : Subgroup G) {γ : A → MulAut G}
    (hmap : ∀ b : A, A.map (γ b : G →* G) = A) : A → MulAut A :=
  fun b ↦ A.MulAutRestrict (γ b) (hmap b)

/-- Definitional unfolding of `Holomorph.IsRelativeGammaFun.restrictOfMapEq`. -/
theorem restrictOfMapEq_def (A : Subgroup G) {γ : A → MulAut G}
    (hmap : ∀ b : A, A.map (γ b : G →* G) = A) :
    restrictOfMapEq A hmap = fun b ↦ A.MulAutRestrict (γ b) (hmap b) := by rfl

/-- Evaluation of `Holomorph.IsRelativeGammaFun.restrictOfMapEq` coerced to `G`. -/
@[simp, grind =]
theorem coe_restrictOfMapEq_apply (A : Subgroup G) {γ : A → MulAut G}
    (hmap : ∀ b : A, A.map (γ b : G →* G) = A) (b a : A) :
    (restrictOfMapEq A hmap b a : G) = γ b a.1 :=
  A.coe_mulAutRestrict_apply (γ b) (hmap b) a

/-- Evaluation of `(Holomorph.IsRelativeGammaFun.restrictOfMapEq _ _ _).symm` coerced to `G`. -/
@[simp, grind =]
theorem coe_restrictOfMapEq_symm_apply (A : Subgroup G) {γ : A → MulAut G}
    (hmap : ∀ b : A, A.map (γ b : G →* G) = A) (b a : A) :
    ((restrictOfMapEq A hmap b).symm a : G) = (γ b).symm a.1 :=
  A.coe_mulAutRestrict_symm_apply (γ b) (hmap b) a

/-- `restrictOfMapEq` induces a function satisfying `IsGammaFunEq` on `A`. -/
theorem isGammaFunEq_restrictOfMapEq (A : Subgroup G) {γ : A → MulAut G}
    (hγ : IsRelativeGammaFun A γ) (hmap : ∀ b : A, A.map (γ b : G →* G) = A) :
    IsGammaFunEq (restrictOfMapEq A hmap) := by
  intro a b; ext c
  have hmem : γ b a.1 * b.1 ∈ A := A.mul_mem (hγ.1 a b) b.2
  have hsub : (restrictOfMapEq A hmap b a * b : A) = ⟨γ b a.1 * b.1, hmem⟩ :=
    Subtype.ext (by rw [Subgroup.coe_mul, coe_restrictOfMapEq_apply])
  rw [hsub]; simp only [coe_restrictOfMapEq_apply, MulAut.mul_apply]
  exact MulEquiv.ext_iff.mp (hγ.2 a b hmem) c.1

/-- Restriction of a relative gamma function `γ : A → MulAut G` to `A → MulAut A` when `A` is
finite. -/
def restrict (A : Subgroup G) [Finite A] {γ : A → MulAut G}
    (hγ : IsRelativeGammaFun A γ) : A → MulAut A :=
  restrictOfMapEq A fun b ↦ A.map_eq_of_mem_of_finite (γ b) fun a ↦ hγ.1 a b

/-- Definitional unfolding of `Holomorph.IsRelativeGammaFun.restrict`. -/
theorem restrict_def (A : Subgroup G) [Finite A] {γ : A → MulAut G}
    (hγ : IsRelativeGammaFun A γ) :
    hγ.restrict A =
      restrictOfMapEq A fun b ↦ A.map_eq_of_mem_of_finite (γ b)
        fun a ↦ ((isRelativeGammaFun_iff A γ).mp hγ).1 a b := by rfl

/-- Evaluation of `Holomorph.IsRelativeGammaFun.restrict` coerced to `G`. -/
@[simp, grind =] theorem coe_restrict_apply (A : Subgroup G) [Finite A] {γ : A → MulAut G}
    (hγ : IsRelativeGammaFun A γ) (b a : A) : (hγ.restrict A b a : G) = γ b a.1 :=
  coe_restrictOfMapEq_apply A _ b a

/-- Evaluation of `(Holomorph.IsRelativeGammaFun.restrict _ _ _).symm` coerced to `G`. -/
@[simp, grind =] theorem coe_restrict_symm_apply (A : Subgroup G) [Finite A] {γ : A → MulAut G}
    (hγ : IsRelativeGammaFun A γ) (b a : A) :
    ((hγ.restrict A b).symm a : G) = (γ b).symm a.1 :=
  coe_restrictOfMapEq_symm_apply A _ b a

/-- The finite restriction `IsRelativeGammaFun.restrict` satisfies `IsGammaFunEq`. -/
theorem isGammaFunEq_restrict (A : Subgroup G) [Finite A] {γ : A → MulAut G}
    (hγ : IsRelativeGammaFun A γ) : IsGammaFunEq (hγ.restrict A) :=
  hγ.isGammaFunEq_restrictOfMapEq A fun b ↦ A.map_eq_of_mem_of_finite (γ b) fun a ↦ hγ.1 a b

/-- Typeclass witness making `GammaCircleGroup (hγ.restrict A)` automatically synthesize its
`Group` structure. -/
instance instFactIsGammaFunEq_restrict (A : Subgroup G) [Finite A] {γ : A → MulAut G}
    (hγ : IsRelativeGammaFun A γ) : Fact (IsGammaFunEq (hγ.restrict A)) :=
  ⟨hγ.isGammaFunEq_restrict A⟩

end IsRelativeGammaFun

end GammaDefs

/-! ### 2. Circle groups, induced skew right braces, and regular subgroup correspondence -/

/-- Type wrapper equipping `G` with the circle group operation `a ∘ b = (γ b) a * b` induced by a
gamma function `γ : G → MulAut G`. -/
structure GammaCircleGroup {G : Type*} [Group G] (γ : G → MulAut G) where
  /-- Wrap an element of `G` into `GammaCircleGroup γ`. -/
  of ::
  /-- Extract the underlying element of `G` from `GammaCircleGroup γ`. -/
  val : G
  deriving DecidableEq

namespace GammaCircleGroup

section Basic

variable {G : Type*} [Group G] {γ : G → MulAut G}

/-- Extensionality for `GammaCircleGroup γ`. -/
@[ext]
theorem ext {x y : GammaCircleGroup γ} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

variable (γ) in
/-- Equivalence between `GammaCircleGroup γ` and `G`. -/
def equiv : GammaCircleGroup γ ≃ G := ⟨val, of, fun _ ↦ rfl, fun _ ↦ rfl⟩

variable (γ) in
/-- Definitional unfolding of `GammaCircleGroup.equiv`. -/
theorem equiv_def : equiv γ = ⟨val, of, fun _ ↦ rfl, fun _ ↦ rfl⟩ := by rfl

/-- Evaluation of `GammaCircleGroup.equiv`. -/
@[simp, grind =] theorem equiv_apply (x : GammaCircleGroup γ) : equiv γ x = x.val := by rfl

/-- Evaluation of `(GammaCircleGroup.equiv γ).symm`. -/
@[simp, grind =] theorem equiv_symm_apply (g : G) : (equiv γ).symm g = of g := by rfl

/-- Extracting `val` of `GammaCircleGroup.of g` yields `g`. -/
@[simp] theorem val_of (g : G) : (of g : GammaCircleGroup γ).val = g := rfl

/-- Wrapping `x.val` via `GammaCircleGroup.of` recovers `x`. -/
@[simp] theorem of_val (x : GammaCircleGroup γ) : of x.val = x := rfl

/-- If `G` is nontrivial, then so is `GammaCircleGroup γ`. -/
instance instNontrivial [Nontrivial G] : Nontrivial (GammaCircleGroup γ) :=
  (equiv γ).symm.injective.nontrivial

/-- `Fintype` instance on `GammaCircleGroup γ` inherited from `G`. -/
instance instFintype [Fintype G] : Fintype (GammaCircleGroup γ) :=
  Fintype.ofEquiv G (equiv γ).symm

/-- `Finite` instance on `GammaCircleGroup γ` inherited from `G`. -/
instance instFinite [Finite G] : Finite (GammaCircleGroup γ) :=
  Finite.of_equiv G (equiv γ).symm

/-- `Nat.card (GammaCircleGroup γ)` equals `Nat.card G`. -/
theorem natCard_eq : Nat.card (GammaCircleGroup γ) = Nat.card G := Nat.card_congr (equiv γ)

/-- Construct the `Group` instance on `GammaCircleGroup γ` from
`hγ : Holomorph.IsGammaFunEq γ`. -/
@[expose, instance_reducible]
def groupOf (γ : G → MulAut G) (hγ : Holomorph.IsGammaFunEq γ) :
    Group (GammaCircleGroup γ) where
  one := of 1
  mul x y := of ((γ y.val) x.val * y.val)
  inv x := of ((γ x.val)⁻¹ x.val⁻¹)
  mul_assoc x y z := ext <| by
    change (γ z.val) ((γ y.val) x.val * y.val) * z.val =
      (γ ((γ z.val) y.val * z.val)) x.val * ((γ z.val) y.val * z.val)
    rw [map_mul, hγ y.val z.val, MulAut.mul_apply, mul_assoc]
  one_mul x := ext <| by change (γ x.val) 1 * x.val = x.val; simp
  mul_one x := ext <| by change (γ 1) x.val * 1 = x.val; rw [hγ.map_one]; simp
  inv_mul_cancel x := ext <| by change (γ x.val) ((γ x.val)⁻¹ x.val⁻¹) * x.val = 1; simp

/-- `Group` instance on `GammaCircleGroup γ` induced by `[Fact (Holomorph.IsGammaFunEq γ)]`. -/
instance instGroup (γ : G → MulAut G) [Fact (Holomorph.IsGammaFunEq γ)] :
    Group (GammaCircleGroup γ) := groupOf γ Fact.out

/-- Underlying `G` element of `1` in `GammaCircleGroup γ`. -/
@[simp, grind =] theorem val_one (γ : G → MulAut G) [Fact (Holomorph.IsGammaFunEq γ)] :
    (1 : GammaCircleGroup γ).val = 1 := by rfl

/-- Underlying `G` element of `x * y` in `GammaCircleGroup γ`. -/
@[simp, grind =] theorem val_mul (γ : G → MulAut G) [Fact (Holomorph.IsGammaFunEq γ)]
    (x y : GammaCircleGroup γ) : (x * y).val = (γ y.val) x.val * y.val := by rfl

/-- Underlying `G` element of `x⁻¹` in `GammaCircleGroup γ`. -/
@[simp, grind =] theorem val_inv (γ : G → MulAut G) [Fact (Holomorph.IsGammaFunEq γ)]
    (x : GammaCircleGroup γ) : x⁻¹.val = (γ x.val)⁻¹ x.val⁻¹ := by rfl

/-- In `GammaCircleGroup γ`, `γ (x⁻¹.val) = (γ x.val)⁻¹`. -/
theorem gamma_val_inv (γ : G → MulAut G) [Fact (Holomorph.IsGammaFunEq γ)]
    (x : GammaCircleGroup γ) : γ x⁻¹.val = (γ x.val)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  have h := (Fact.out : Holomorph.IsGammaFunEq γ) x⁻¹.val x.val
  rw [← val_mul, inv_mul_cancel, val_one, (Fact.out : Holomorph.IsGammaFunEq γ).map_one] at h
  exact h.symm

/-- For `k` with `γ k = 1`, right multiplication in `GammaCircleGroup γ` reduces to multiplication
in `G`. -/
theorem val_mul_of_gamma_eq_one (γ : G → MulAut G) [Fact (Holomorph.IsGammaFunEq γ)]
    (x k : GammaCircleGroup γ) (hk : γ k.val = 1) : (x * k).val = x.val * k.val := by
  rw [val_mul, hk, MulAut.one_apply]

end Basic

end GammaCircleGroup

/-- Type wrapper equipping `G` with the skew right brace structure `(G, *, ∘)` induced by a gamma
function `γ : G → MulAut G`, where brace addition `+` is multiplication in `G` and brace
multiplication `*` is `Holomorph.gammaCircleOp γ`. -/
structure GammaSkewRightBrace {G : Type*} [Group G] (γ : G → MulAut G) where
  /-- Wrap an element of `G` into `GammaSkewRightBrace γ`. -/
  of ::
  /-- Extract the underlying element of `G` from `GammaSkewRightBrace γ`. -/
  val : G
  deriving DecidableEq

namespace GammaSkewRightBrace

section Basic

variable {G : Type*} [Group G] {γ : G → MulAut G}

/-- Extensionality for `GammaSkewRightBrace γ`. -/
@[ext]
theorem ext {x y : GammaSkewRightBrace γ} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

variable (γ) in
/-- Equivalence between `GammaSkewRightBrace γ` and `G`. -/
def equiv : GammaSkewRightBrace γ ≃ G := ⟨val, of, fun _ ↦ rfl, fun _ ↦ rfl⟩

variable (γ) in
/-- Definitional unfolding of `GammaSkewRightBrace.equiv`. -/
theorem equiv_def : equiv γ = ⟨val, of, fun _ ↦ rfl, fun _ ↦ rfl⟩ := by rfl

/-- Evaluation of `GammaSkewRightBrace.equiv`. -/
@[simp, grind =] theorem equiv_apply (x : GammaSkewRightBrace γ) : equiv γ x = x.val := by rfl

/-- Evaluation of `(GammaSkewRightBrace.equiv γ).symm`. -/
@[simp, grind =] theorem equiv_symm_apply (g : G) : (equiv γ).symm g = of g := by rfl

/-- Extracting `val` of `GammaSkewRightBrace.of g` yields `g`. -/
@[simp] theorem val_of (g : G) : (of g : GammaSkewRightBrace γ).val = g := rfl

/-- Wrapping `x.val` via `GammaSkewRightBrace.of` recovers `x`. -/
@[simp] theorem of_val (x : GammaSkewRightBrace γ) : of x.val = x := rfl

/-- If `G` is nontrivial, then so is `GammaSkewRightBrace γ`. -/
instance instNontrivial [Nontrivial G] : Nontrivial (GammaSkewRightBrace γ) :=
  (equiv γ).symm.injective.nontrivial

/-- `Fintype` instance on `GammaSkewRightBrace γ` inherited from `G`. -/
instance instFintype [Fintype G] : Fintype (GammaSkewRightBrace γ) :=
  Fintype.ofEquiv G (equiv γ).symm

/-- `Finite` instance on `GammaSkewRightBrace γ` inherited from `G`. -/
instance instFinite [Finite G] : Finite (GammaSkewRightBrace γ) :=
  Finite.of_equiv G (equiv γ).symm

/-- Additive group structure on `GammaSkewRightBrace γ` inherited from `Group G`. -/
instance instAddGroup (γ : G → MulAut G) : AddGroup (GammaSkewRightBrace γ) where
  zero := of 1
  add x y := of (x.val * y.val)
  neg x := of x.val⁻¹
  sub x y := of (x.val * y.val⁻¹)
  nsmul n x := of (x.val ^ n); zsmul n x := of (x.val ^ n)
  add_assoc x y z := ext (mul_assoc x.val y.val z.val)
  zero_add x := ext (one_mul x.val); add_zero x := ext (mul_one x.val)
  neg_add_cancel x := ext (inv_mul_cancel x.val); sub_eq_add_neg _ _ := rfl
  nsmul_zero x := ext (pow_zero x.val); nsmul_succ n x := ext (pow_succ x.val n)
  zsmul_zero' x := ext (zpow_zero x.val)
  zsmul_succ' n x := ext (by
    change x.val ^ (n.succ : ℤ) = x.val ^ (n : ℤ) * x.val
    rw [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, zpow_add_one])
  zsmul_neg' n x := ext (by
    change x.val ^ Int.negSucc n = (x.val ^ ((n.succ : ℕ) : ℤ))⁻¹
    rw [zpow_negSucc, zpow_natCast])

/-- Underlying `G` element of `0` in `GammaSkewRightBrace γ`. -/
@[simp, grind =] theorem val_zero (γ : G → MulAut G) :
    (0 : GammaSkewRightBrace γ).val = 1 := by rfl

/-- Underlying `G` element of `x + y` in `GammaSkewRightBrace γ`. -/
@[simp, grind =] theorem val_add (γ : G → MulAut G) (x y : GammaSkewRightBrace γ) :
    (x + y).val = x.val * y.val := by rfl

/-- Underlying `G` element of `-x` in `GammaSkewRightBrace γ`. -/
@[simp, grind =] theorem val_neg (γ : G → MulAut G) (x : GammaSkewRightBrace γ) :
    (-x).val = x.val⁻¹ := by rfl

/-- Underlying `G` element of `x - y` in `GammaSkewRightBrace γ`. -/
@[simp, grind =] theorem val_sub (γ : G → MulAut G) (x y : GammaSkewRightBrace γ) :
    (x - y).val = x.val * y.val⁻¹ := by rfl

/-- Construct the `Group` instance on `GammaSkewRightBrace γ` from
`hγ : Holomorph.IsGammaFunEq γ`. -/
@[expose, instance_reducible]
def groupOf (γ : G → MulAut G) (hγ : Holomorph.IsGammaFunEq γ) :
    Group (GammaSkewRightBrace γ) where
  one := of 1
  mul x y := of ((γ y.val) x.val * y.val)
  inv x := of ((γ x.val)⁻¹ x.val⁻¹)
  mul_assoc x y z := ext <| by
    change (γ z.val) ((γ y.val) x.val * y.val) * z.val =
      (γ ((γ z.val) y.val * z.val)) x.val * ((γ z.val) y.val * z.val)
    rw [map_mul, hγ y.val z.val, MulAut.mul_apply, mul_assoc]
  one_mul x := ext <| by change (γ x.val) 1 * x.val = x.val; simp
  mul_one x := ext <| by change (γ 1) x.val * 1 = x.val; rw [hγ.map_one]; simp
  inv_mul_cancel x := ext <| by change (γ x.val) ((γ x.val)⁻¹ x.val⁻¹) * x.val = 1; simp

/-- `Group` instance on `GammaSkewRightBrace γ` induced by `[Fact (Holomorph.IsGammaFunEq γ)]`.
-/
instance instGroup (γ : G → MulAut G) [Fact (Holomorph.IsGammaFunEq γ)] :
    Group (GammaSkewRightBrace γ) := groupOf γ Fact.out

/-- Underlying `G` element of `1` in `GammaSkewRightBrace γ`. -/
@[grind =] theorem val_one (γ : G → MulAut G) [Fact (Holomorph.IsGammaFunEq γ)] :
    (1 : GammaSkewRightBrace γ).val = 1 := by rfl

/-- Underlying `G` element of `x * y` in `GammaSkewRightBrace γ`. -/
@[simp, grind =] theorem val_mul (γ : G → MulAut G) [Fact (Holomorph.IsGammaFunEq γ)]
    (x y : GammaSkewRightBrace γ) : (x * y).val = (γ y.val) x.val * y.val := by rfl

/-- Underlying `G` element of `x⁻¹` in `GammaSkewRightBrace γ`. -/
@[simp, grind =] theorem val_inv (γ : G → MulAut G) [Fact (Holomorph.IsGammaFunEq γ)]
    (x : GammaSkewRightBrace γ) : x⁻¹.val = (γ x.val)⁻¹ x.val⁻¹ := by rfl

/-- In `GammaSkewRightBrace γ`, `γ (x⁻¹.val) = (γ x.val)⁻¹`. -/
theorem gamma_val_inv (γ : G → MulAut G) [Fact (Holomorph.IsGammaFunEq γ)]
    (x : GammaSkewRightBrace γ) : γ x⁻¹.val = (γ x.val)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  have h := (Fact.out : Holomorph.IsGammaFunEq γ) x⁻¹.val x.val
  rw [← val_mul, inv_mul_cancel, val_one, (Fact.out : Holomorph.IsGammaFunEq γ).map_one] at h
  exact h.symm

/-- Construct `SkewRightBrace (GammaSkewRightBrace γ)` from `hγ : Holomorph.IsGammaFunEq γ`. -/
@[expose, instance_reducible]
def skewRightBraceOf (γ : G → MulAut G) (hγ : Holomorph.IsGammaFunEq γ) :
    SkewRightBrace (GammaSkewRightBrace γ) where
  toAddGroup := instAddGroup γ
  toGroup := groupOf γ hγ
  add_mul a b c := ext <| by
    change (γ c.val) (a.val * b.val) * c.val =
      ((γ c.val) a.val * c.val) * c.val⁻¹ * ((γ c.val) b.val * c.val)
    simp [map_mul, mul_assoc]

/-- `SkewRightBrace` instance on `GammaSkewRightBrace γ` induced by
`[Fact (Holomorph.IsGammaFunEq γ)]`. -/
instance instSkewRightBrace (γ : G → MulAut G) [Fact (Holomorph.IsGammaFunEq γ)] :
    SkewRightBrace (GammaSkewRightBrace γ) := skewRightBraceOf γ Fact.out

/-- Canonical multiplicative isomorphism from `GammaSkewRightBrace γ` onto
`GammaCircleGroup γ`. -/
def toCircleMulEquiv (γ : G → MulAut G) [Fact (Holomorph.IsGammaFunEq γ)] :
    GammaSkewRightBrace γ ≃* GammaCircleGroup γ where
  toFun x := GammaCircleGroup.of x.val; invFun x := of x.val
  left_inv _ := rfl; right_inv _ := rfl
  map_mul' _ _ := GammaCircleGroup.ext (by rw [GammaCircleGroup.val_mul, val_mul])

/-- Definitional unfolding of `GammaSkewRightBrace.toCircleMulEquiv`. -/
theorem toCircleMulEquiv_def (γ : G → MulAut G) [Fact (Holomorph.IsGammaFunEq γ)] :
    toCircleMulEquiv γ =
      { toFun := fun x ↦ GammaCircleGroup.of x.val
        invFun := fun x ↦ of x.val
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦
          GammaCircleGroup.ext (by rw [GammaCircleGroup.val_mul, val_mul]) } := by rfl

/-- Evaluation of `GammaSkewRightBrace.toCircleMulEquiv`. -/
@[simp, grind =]
theorem toCircleMulEquiv_apply (γ : G → MulAut G) [Fact (Holomorph.IsGammaFunEq γ)]
    (x : GammaSkewRightBrace γ) : toCircleMulEquiv γ x = GammaCircleGroup.of x.val := by rfl

/-- Evaluation of `(GammaSkewRightBrace.toCircleMulEquiv γ).symm`. -/
@[simp, grind =]
theorem toCircleMulEquiv_symm_apply (γ : G → MulAut G) [Fact (Holomorph.IsGammaFunEq γ)]
    (x : GammaCircleGroup γ) : (toCircleMulEquiv γ).symm x = of x.val := by rfl

/-- `SkewRightBrace.gammaFun` on `GammaSkewRightBrace γ` coincides with `γ`. -/
@[grind =]
theorem val_gammaFun (γ : G → MulAut G) [Fact (Holomorph.IsGammaFunEq γ)]
    (b a : GammaSkewRightBrace γ) : (SkewRightBrace.gammaFun b a).val = (γ b.val) a.val := by
  rw [SkewRightBrace.gammaFun_apply, val_sub, val_mul, mul_inv_cancel_right]

/-- `GammaSkewRightBrace γ` is a trivial skew right brace iff `γ g = 1` for all `g : G`. -/
theorem isTrivial_iff (γ : G → MulAut G) [Fact (Holomorph.IsGammaFunEq γ)] :
    SkewRightBrace.IsTrivial (GammaSkewRightBrace γ) ↔ ∀ g : G, γ g = 1 := by
  rw [SkewRightBrace.isTrivial_iff]
  refine ⟨fun h g ↦ MulEquiv.ext fun x ↦ ?_, fun h a b ↦ ext ?_⟩
  · have hx := congrArg val (h (of x) (of g))
    rw [val_mul, val_add, val_of, val_of] at hx
    exact mul_right_cancel hx
  · rw [val_mul, val_add, h b.val, MulAut.one_apply]

end Basic

end GammaSkewRightBrace

namespace GammaCircleGroup

section Homomorphisms

variable {G : Type*} [Group G] (γ : G → MulAut G) [Fact (Holomorph.IsGammaFunEq γ)]

/-- Homomorphism `(GammaCircleGroup γ)ᵐᵒᵖ →* MulAut G` sending `op (of g)` to `γ g`. -/
def gammaHom : (GammaCircleGroup γ)ᵐᵒᵖ →* MulAut G where
  toFun g := γ g.unop.val
  map_one' := by
    rw [MulOpposite.unop_one, val_one, (Fact.out : Holomorph.IsGammaFunEq γ).map_one]
  map_mul' g h := by
    rw [MulOpposite.unop_mul, val_mul,
      (Fact.out : Holomorph.IsGammaFunEq γ) h.unop.val g.unop.val]

/-- Definitional unfolding of `GammaCircleGroup.gammaHom`. -/
theorem gammaHom_def : gammaHom γ = {
    toFun := fun g ↦ γ g.unop.val
    map_one' := by
      rw [MulOpposite.unop_one, val_one, (Fact.out : Holomorph.IsGammaFunEq γ).map_one]
    map_mul' := fun g h ↦ by
      rw [MulOpposite.unop_mul, val_mul,
        (Fact.out : Holomorph.IsGammaFunEq γ) h.unop.val g.unop.val] } := by rfl

/-- Evaluation of `GammaCircleGroup.gammaHom`. -/
@[simp, grind =]
theorem gammaHom_apply (g : (GammaCircleGroup γ)ᵐᵒᵖ) : gammaHom γ g = γ g.unop.val := by rfl

/-- Permutation homomorphism `(GammaCircleGroup γ)ᵐᵒᵖ →* Equiv.Perm G` sending `op (of g)` to
`(γ g).affineMap g`. -/
def toPermHom : (GammaCircleGroup γ)ᵐᵒᵖ →* Equiv.Perm G where
  toFun g := (γ g.unop.val).affineMap g.unop.val
  map_one' := by
    rw [MulOpposite.unop_one, val_one, (Fact.out : Holomorph.IsGammaFunEq γ).map_one,
      MulAut.affineMap_one_right, map_one]
  map_mul' g h := by
    rw [MulOpposite.unop_mul, val_mul, MulAut.affineMap_mul,
      (Fact.out : Holomorph.IsGammaFunEq γ) h.unop.val g.unop.val]

/-- Definitional unfolding of `GammaCircleGroup.toPermHom`. -/
theorem toPermHom_def :
    toPermHom γ =
      { toFun := fun g ↦ (γ g.unop.val).affineMap g.unop.val
        map_one' := by
          rw [MulOpposite.unop_one, val_one, (Fact.out : Holomorph.IsGammaFunEq γ).map_one,
            MulAut.affineMap_one_right, map_one]
        map_mul' := fun g h ↦ by
          rw [MulOpposite.unop_mul, val_mul, MulAut.affineMap_mul,
            (Fact.out : Holomorph.IsGammaFunEq γ) h.unop.val g.unop.val] } := by rfl

/-- Evaluation of `GammaCircleGroup.toPermHom`. -/
@[simp, grind =]
theorem toPermHom_apply (g : (GammaCircleGroup γ)ᵐᵒᵖ) :
    toPermHom γ g = (γ g.unop.val).affineMap g.unop.val := by rfl

/-- `GammaCircleGroup.toPermHom γ` is injective. -/
theorem toPermHom_injective : Function.Injective (toPermHom γ) := by
  intro g h heq
  apply MulOpposite.unop_injective
  apply GammaCircleGroup.ext
  simpa [toPermHom_apply, MulAut.affineMap_apply] using Equiv.Perm.ext_iff.mp heq 1

end Homomorphisms

end GammaCircleGroup

section RegularSubgroupCorrespondence

variable {G : Type*} [Group G]

/-- Regular subgroup of `Equiv.Perm G` associated with a gamma function `γ : G → MulAut G`
satisfying `IsGammaFunEq γ`. -/
def regularSubgroupOfGamma (γ : G → MulAut G) (hγ : IsGammaFunEq γ) : Subgroup (Equiv.Perm G) :=
  let instFact : Fact (IsGammaFunEq γ) := ⟨hγ⟩
  (@GammaCircleGroup.toPermHom G _ γ instFact).range

/-- Definitional unfolding of `Holomorph.regularSubgroupOfGamma`. -/
theorem regularSubgroupOfGamma_def (γ : G → MulAut G) (hγ : IsGammaFunEq γ) :
    regularSubgroupOfGamma γ hγ =
      let instFact : Fact (IsGammaFunEq γ) := ⟨hγ⟩
      (@GammaCircleGroup.toPermHom G _ γ instFact).range := by rfl

/-- Membership characterization for `Holomorph.regularSubgroupOfGamma`. -/
@[simp, grind =]
theorem mem_regularSubgroupOfGamma_iff {γ : G → MulAut G} (hγ : IsGammaFunEq γ)
    {π : Equiv.Perm G} :
    π ∈ regularSubgroupOfGamma γ hγ ↔ ∃ g : G, (γ g).affineMap g = π := by
  let instFact : Fact (IsGammaFunEq γ) := ⟨hγ⟩
  change π ∈ (@GammaCircleGroup.toPermHom G _ γ instFact).range ↔ _
  rw [MonoidHom.mem_range]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x.unop.val, hx⟩,
    fun ⟨g, hg⟩ ↦ ⟨MulOpposite.op (GammaCircleGroup.of g), hg⟩⟩

/-- `(γ g).affineMap g` belongs to `regularSubgroupOfGamma γ hγ` for every `g : G`. -/
theorem affineMap_mem_regularSubgroupOfGamma {γ : G → MulAut G} (hγ : IsGammaFunEq γ) (g : G) :
    (γ g).affineMap g ∈ regularSubgroupOfGamma γ hγ :=
  (mem_regularSubgroupOfGamma_iff hγ).mpr ⟨g, rfl⟩

/-- `α.affineMap g ∈ regularSubgroupOfGamma γ hγ` iff `α = γ g`. -/
theorem affineMap_mem_regularSubgroupOfGamma_iff {γ : G → MulAut G} (hγ : IsGammaFunEq γ)
    (α : MulAut G) (g : G) : α.affineMap g ∈ regularSubgroupOfGamma γ hγ ↔ α = γ g := by
  rw [mem_regularSubgroupOfGamma_iff]; refine ⟨?_, fun h ↦ ⟨g, h ▸ rfl⟩⟩
  rintro ⟨h, hh⟩; obtain ⟨hα, hg⟩ := MulAut.affineMap_eq_iff.mp hh; rw [← hg, hα]

/-- `regularSubgroupOfGamma γ hγ` is contained in `rightHolomorph G`. -/
theorem regularSubgroupOfGamma_le_rightHolomorph (γ : G → MulAut G) (hγ : IsGammaFunEq γ) :
    regularSubgroupOfGamma γ hγ ≤ rightHolomorph G := by
  rintro _ hπ; rcases (mem_regularSubgroupOfGamma_iff hγ).mp hπ with ⟨g, rfl⟩
  exact affineMap_mem_rightHolomorph (γ g) g

/-- `regularSubgroupOfGamma γ hγ` acts regularly on `G` (`MulAction.IsRegular`). -/
theorem regularSubgroupOfGamma_isRegular (γ : G → MulAut G) (hγ : IsGammaFunEq γ) :
    MulAction.IsRegular (regularSubgroupOfGamma γ hγ) G := by
  rw [isRegular_iff_existsUnique_affineMap (regularSubgroupOfGamma_le_rightHolomorph γ hγ)]
  exact fun g ↦ ⟨γ g, affineMap_mem_regularSubgroupOfGamma hγ g,
    fun β hβ ↦ (affineMap_mem_regularSubgroupOfGamma_iff hγ β g).mp hβ⟩

/-- Extract the gamma function `G → MulAut G` associated with a regular subgroup
`N ≤ rightHolomorph G`. -/
noncomputable def gammaOfRegularSubgroup (N : Subgroup (Equiv.Perm G))
    (hreg : MulAction.IsRegular N G) (hle : N ≤ rightHolomorph G) (g : G) : MulAut G :=
  ((isRegular_iff_existsUnique_affineMap hle).mp hreg g).choose

/-- Definitional unfolding of `Holomorph.gammaOfRegularSubgroup`. -/
theorem gammaOfRegularSubgroup_def (N : Subgroup (Equiv.Perm G))
    (hreg : MulAction.IsRegular N G) (hle : N ≤ rightHolomorph G) :
    gammaOfRegularSubgroup N hreg hle =
      fun g ↦ ((isRegular_iff_existsUnique_affineMap hle).mp hreg g).choose := by rfl

/-- `(gammaOfRegularSubgroup N hreg hle g).affineMap g` belongs to `N`. -/
theorem affineMap_gammaOfRegularSubgroup_mem (N : Subgroup (Equiv.Perm G))
    (hreg : MulAction.IsRegular N G) (hle : N ≤ rightHolomorph G) (g : G) :
    (gammaOfRegularSubgroup N hreg hle g).affineMap g ∈ N :=
  ((isRegular_iff_existsUnique_affineMap hle).mp hreg g).choose_spec.1

/-- `α.affineMap g ∈ N` iff `α = gammaOfRegularSubgroup N hreg hle g`. -/
theorem affineMap_mem_iff_eq_gammaOfRegularSubgroup {N : Subgroup (Equiv.Perm G)}
    (hreg : MulAction.IsRegular N G) (hle : N ≤ rightHolomorph G) (α : MulAut G) (g : G) :
    α.affineMap g ∈ N ↔ α = gammaOfRegularSubgroup N hreg hle g :=
  ⟨fun h ↦ ((isRegular_iff_existsUnique_affineMap hle).mp hreg g).choose_spec.2 α h,
    fun h ↦ h ▸ affineMap_gammaOfRegularSubgroup_mem N hreg hle g⟩

/-- The gamma function extracted from `N ≤ rightHolomorph G` satisfies `IsGammaFunEq`. -/
theorem isGammaFunEq_gammaOfRegularSubgroup {N : Subgroup (Equiv.Perm G)}
    (hreg : MulAction.IsRegular N G) (hle : N ≤ rightHolomorph G) :
    IsGammaFunEq (gammaOfRegularSubgroup N hreg hle) := by
  intro g h
  have hmul : (gammaOfRegularSubgroup N hreg hle h).affineMap h *
      (gammaOfRegularSubgroup N hreg hle g).affineMap g ∈ N :=
    N.mul_mem (affineMap_gammaOfRegularSubgroup_mem N hreg hle h)
      (affineMap_gammaOfRegularSubgroup_mem N hreg hle g)
  rw [MulAut.affineMap_mul] at hmul
  exact ((affineMap_mem_iff_eq_gammaOfRegularSubgroup hreg hle _ _).mp hmul).symm

/-- `regularSubgroupOfGamma` recovers `N` from `gammaOfRegularSubgroup N hreg hle`. -/
theorem regularSubgroupOfGamma_gammaOfRegularSubgroup {N : Subgroup (Equiv.Perm G)}
    (hreg : MulAction.IsRegular N G) (hle : N ≤ rightHolomorph G) :
    regularSubgroupOfGamma (gammaOfRegularSubgroup N hreg hle)
      (isGammaFunEq_gammaOfRegularSubgroup hreg hle) = N := by
  ext π; rw [mem_regularSubgroupOfGamma_iff]
  refine ⟨fun ⟨g, hg⟩ ↦ hg ▸ affineMap_gammaOfRegularSubgroup_mem N hreg hle g, fun hπ ↦ ?_⟩
  rcases mem_rightHolomorph_iff.mp (hle hπ) with ⟨g, α, rfl⟩
  exact ⟨g, ((affineMap_mem_iff_eq_gammaOfRegularSubgroup hreg hle α g).mp hπ) ▸ rfl⟩

/-- `gammaOfRegularSubgroup` recovers `γ` from `regularSubgroupOfGamma γ hγ`. -/
theorem gammaOfRegularSubgroup_regularSubgroupOfGamma {γ : G → MulAut G} (hγ : IsGammaFunEq γ) :
    gammaOfRegularSubgroup (regularSubgroupOfGamma γ hγ)
      (regularSubgroupOfGamma_isRegular γ hγ)
      (regularSubgroupOfGamma_le_rightHolomorph γ hγ) = γ := by
  funext g
  have hmem := affineMap_gammaOfRegularSubgroup_mem (regularSubgroupOfGamma γ hγ)
    (regularSubgroupOfGamma_isRegular γ hγ) (regularSubgroupOfGamma_le_rightHolomorph γ hγ) g
  exact (affineMap_mem_regularSubgroupOfGamma_iff hγ _ g).mp hmem

variable (G) in
/-- Equivalence between regular subgroups `N ≤ rightHolomorph G` (`MulAction.IsRegular N G`) and
functions `γ : G → MulAut G` satisfying `IsGammaFunEq γ`. -/
noncomputable def regularSubgroupEquivGammaFun :
    {N : Subgroup (Equiv.Perm G) // MulAction.IsRegular N G ∧ N ≤ rightHolomorph G} ≃
      {γ : G → MulAut G // IsGammaFunEq γ} where
  toFun N :=
    ⟨gammaOfRegularSubgroup N.1 N.2.1 N.2.2, isGammaFunEq_gammaOfRegularSubgroup N.2.1 N.2.2⟩
  invFun γ := ⟨regularSubgroupOfGamma γ.1 γ.2,
    regularSubgroupOfGamma_isRegular γ.1 γ.2, regularSubgroupOfGamma_le_rightHolomorph γ.1 γ.2⟩
  left_inv N := Subtype.ext (regularSubgroupOfGamma_gammaOfRegularSubgroup N.2.1 N.2.2)
  right_inv γ := Subtype.ext (gammaOfRegularSubgroup_regularSubgroupOfGamma γ.2)

variable (G) in
/-- Definitional unfolding of `Holomorph.regularSubgroupEquivGammaFun`. -/
theorem regularSubgroupEquivGammaFun_def :
    regularSubgroupEquivGammaFun G =
      { toFun := fun N ↦
          ⟨gammaOfRegularSubgroup N.1 N.2.1 N.2.2,
            isGammaFunEq_gammaOfRegularSubgroup N.2.1 N.2.2⟩
        invFun := fun γ ↦
          ⟨regularSubgroupOfGamma γ.1 γ.2,
            regularSubgroupOfGamma_isRegular γ.1 γ.2,
            regularSubgroupOfGamma_le_rightHolomorph γ.1 γ.2⟩
        left_inv := fun N ↦
          Subtype.ext (regularSubgroupOfGamma_gammaOfRegularSubgroup N.2.1 N.2.2)
        right_inv := fun γ ↦ Subtype.ext (gammaOfRegularSubgroup_regularSubgroupOfGamma γ.2) } :=
  by rfl

/-- Evaluation of `Holomorph.regularSubgroupEquivGammaFun` on the underlying function. -/
@[simp, grind =] theorem regularSubgroupEquivGammaFun_apply
    (N : {N : Subgroup (Equiv.Perm G) // MulAction.IsRegular N G ∧ N ≤ rightHolomorph G}) :
    (regularSubgroupEquivGammaFun G N : G → MulAut G) =
      gammaOfRegularSubgroup N.1 N.2.1 N.2.2 := by rfl

/-- Evaluation of `(Holomorph.regularSubgroupEquivGammaFun G).symm` on the underlying subgroup. -/
@[simp, grind =] theorem regularSubgroupEquivGammaFun_symm_apply
    (γ : {γ : G → MulAut G // IsGammaFunEq γ}) :
    ((regularSubgroupEquivGammaFun G).symm γ : Subgroup (Equiv.Perm G)) =
      regularSubgroupOfGamma γ.1 γ.2 := by rfl

/-- Correspondence identifying
`(N.subgroupOf (rightHolomorph G)).map (rightHolomorphMulEquiv G).symm` with
`N.comap (rightAffineHom G)` and with elements `⟨g⁻¹, γ g⟩`. -/
theorem map_rightHolomorphMulEquiv_symm_regularSubgroup {γ : G → MulAut G} (hγ : IsGammaFunEq γ) :
    ((regularSubgroupOfGamma γ hγ).subgroupOf (rightHolomorph G)).map
        (rightHolomorphMulEquiv G).symm.toMonoidHom =
      (regularSubgroupOfGamma γ hγ).comap (rightAffineHom G) ∧
      ∀ w : Holomorph G,
        w ∈ ((regularSubgroupOfGamma γ hγ).subgroupOf (rightHolomorph G)).map
          (rightHolomorphMulEquiv G).symm.toMonoidHom ↔ w.right = γ w.left⁻¹ := by
  have hmap : ((regularSubgroupOfGamma γ hγ).subgroupOf (rightHolomorph G)).map
      (rightHolomorphMulEquiv G).symm.toMonoidHom =
      (regularSubgroupOfGamma γ hγ).comap (rightAffineHom G) := by
    ext w
    simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, MulEquiv.coe_toMonoidHom,
      Subgroup.mem_comap]
    refine ⟨?_, fun hw ↦ ⟨⟨rightAffineHom G w, rightAffineHom_mem_rightHolomorph w⟩, hw, ?_⟩⟩
    · rintro ⟨π, hπ, rfl⟩
      have heq : rightAffineHom G ((rightHolomorphMulEquiv G).symm π) = (π : Equiv.Perm G) := by
        rw [← coe_rightHolomorphMulEquiv_eq_rightAffineHom]
        exact congrArg Subtype.val ((rightHolomorphMulEquiv G).apply_symm_apply π)
      rwa [heq]
    · apply (rightHolomorphMulEquiv G).injective
      apply Subtype.ext
      rw [(rightHolomorphMulEquiv G).apply_symm_apply,
        coe_rightHolomorphMulEquiv_eq_rightAffineHom]
  refine ⟨hmap, fun w ↦ ?_⟩
  rw [hmap, Subgroup.mem_comap, rightAffineHom_def, affineMap_mem_regularSubgroupOfGamma_iff]

variable (G) in
/-- Automorphism subgroup `((MulAut.toPerm G).range).subgroupOf (rightHolomorph G)` inside
`rightHolomorph G`. -/
def autSubgroupRightHolomorph : Subgroup (rightHolomorph G) :=
  ((MulAut.toPerm G).range).subgroupOf (rightHolomorph G)

variable (G) in
/-- Definitional unfolding of `Holomorph.autSubgroupRightHolomorph`. -/
theorem autSubgroupRightHolomorph_def :
    autSubgroupRightHolomorph G =
      ((MulAut.toPerm G).range).subgroupOf (rightHolomorph G) := by rfl

/-- Membership characterization for `Holomorph.autSubgroupRightHolomorph`. -/
@[simp, grind =]
theorem mem_autSubgroupRightHolomorph_iff {w : rightHolomorph G} :
    w ∈ autSubgroupRightHolomorph G ↔
      ∃ α : MulAut G, MulAut.toPerm G α = (w : Equiv.Perm G) :=
  Iff.rfl

/-- Inside `rightHolomorph G`, any regular subgroup `N ≤ rightHolomorph G`
(`MulAction.IsRegular N G`) and `autSubgroupRightHolomorph G` are complementary. -/
theorem isComplement'_regularSubgroup_autSubgroup {N : Subgroup (Equiv.Perm G)}
    (hreg : MulAction.IsRegular N G) (hle : N ≤ rightHolomorph G) :
    (N.subgroupOf (rightHolomorph G)).IsComplement' (autSubgroupRightHolomorph G) := by
  refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_
  · rw [Subgroup.disjoint_def]
    rintro w hwN ⟨α, hα⟩
    have h1 : (w : Equiv.Perm G) 1 = 1 := by
      rw [Subgroup.coe_subtype] at hα; rw [← hα]; exact map_one α
    have heq : (⟨w.1, hwN⟩ : N) = 1 :=
      (MulAction.isSemiregular_iff_eq_one_of_smul_eq N G).mp hreg.isSemiregular ⟨w.1, hwN⟩ 1 h1
    exact Subtype.ext (congrArg (Subtype.val : N → Equiv.Perm G) heq)
  · rw [Set.eq_univ_iff_forall]
    intro w
    rcases mem_rightHolomorph_iff.mp w.2 with ⟨g, α, hw⟩
    let γ := gammaOfRegularSubgroup N hreg hle
    refine ⟨⟨(γ g).affineMap g, hle (affineMap_gammaOfRegularSubgroup_mem N hreg hle g)⟩,
      affineMap_gammaOfRegularSubgroup_mem N hreg hle g,
      ⟨MulAut.toPerm G ((γ g)⁻¹ * α), toPerm_mem_rightHolomorph _⟩,
      mem_autSubgroupRightHolomorph_iff.mpr ⟨(γ g)⁻¹ * α, rfl⟩, Subtype.ext ?_⟩
    change (γ g).affineMap g * MulAut.toPerm G ((γ g)⁻¹ * α) = (w : Equiv.Perm G)
    rw [← MulAut.affineMap_one_right, MulAut.affineMap_mul, map_one, one_mul,
      mul_inv_cancel_left, ← hw]

end RegularSubgroupCorrespondence

namespace GammaCircleGroup

section Correspondence

variable {G : Type*} [Group G] (γ : G → MulAut G)

/-- Explicit group isomorphism
`(GammaCircleGroup γ)ᵐᵒᵖ ≃* Holomorph.regularSubgroupOfGamma γ Fact.out`. -/
noncomputable def mulEquivRegularSubgroup [Fact (Holomorph.IsGammaFunEq γ)] :
    (GammaCircleGroup γ)ᵐᵒᵖ ≃*
      Holomorph.regularSubgroupOfGamma γ (Fact.out : Holomorph.IsGammaFunEq γ) :=
  MulEquiv.ofBijective ((toPermHom γ).codRestrict _ fun x ↦
      (Holomorph.mem_regularSubgroupOfGamma_iff Fact.out).mpr ⟨x.unop.val, rfl⟩)
    ⟨fun _ _ h ↦ toPermHom_injective γ (congrArg Subtype.val h), fun ⟨_, hπ⟩ ↦ by
      rcases (Holomorph.mem_regularSubgroupOfGamma_iff Fact.out).mp hπ with ⟨g, rfl⟩
      exact ⟨MulOpposite.op (of g), Subtype.ext rfl⟩⟩

/-- Definitional unfolding of `GammaCircleGroup.mulEquivRegularSubgroup`. -/
theorem mulEquivRegularSubgroup_def [Fact (Holomorph.IsGammaFunEq γ)] :
    mulEquivRegularSubgroup γ =
      MulEquiv.ofBijective ((toPermHom γ).codRestrict _ fun x ↦
          (Holomorph.mem_regularSubgroupOfGamma_iff Fact.out).mpr
            ⟨x.unop.val, (toPermHom_apply γ x).symm⟩)
        ⟨fun _ _ h ↦ toPermHom_injective γ (congrArg Subtype.val h), fun ⟨π, hπ⟩ ↦ by
          rcases (Holomorph.mem_regularSubgroupOfGamma_iff Fact.out).mp hπ with ⟨g, hg⟩
          refine ⟨MulOpposite.op (of g), Subtype.ext ?_⟩
          simp [toPermHom_apply, hg]⟩ := by
  rfl

/-- Evaluation of `GammaCircleGroup.mulEquivRegularSubgroup` coerced to `Equiv.Perm G`. -/
@[simp, grind =]
theorem coe_mulEquivRegularSubgroup_apply [Fact (Holomorph.IsGammaFunEq γ)]
    (x : (GammaCircleGroup γ)ᵐᵒᵖ) :
    (mulEquivRegularSubgroup γ x : Equiv.Perm G) = (γ x.unop.val).affineMap x.unop.val := by rfl

/-- Evaluation of `(GammaCircleGroup.mulEquivRegularSubgroup γ).symm` on an affine generator. -/
@[simp, grind =]
theorem mulEquivRegularSubgroup_symm_apply_val [Fact (Holomorph.IsGammaFunEq γ)] (g : G) :
    ((mulEquivRegularSubgroup γ).symm
      ⟨(γ g).affineMap g, Holomorph.affineMap_mem_regularSubgroupOfGamma Fact.out g⟩).unop =
      of g := by
  rw [← MulOpposite.unop_op (of g)]
  apply congrArg MulOpposite.unop
  apply (mulEquivRegularSubgroup γ).injective
  rw [MulEquiv.apply_symm_apply]
  apply Subtype.ext
  rw [coe_mulEquivRegularSubgroup_apply, MulOpposite.unop_op, val_of]

/-- Evaluation of `(GammaCircleGroup.mulEquivRegularSubgroup γ).symm` at an arbitrary element of
`Holomorph.regularSubgroupOfGamma γ Fact.out`. -/
theorem mulEquivRegularSubgroup_symm_apply [Fact (Holomorph.IsGammaFunEq γ)]
    (π : Holomorph.regularSubgroupOfGamma γ (Fact.out : Holomorph.IsGammaFunEq γ)) :
    (mulEquivRegularSubgroup γ).symm π = MulOpposite.op (of ((π : Equiv.Perm G) 1)) := by
  rcases (Holomorph.mem_regularSubgroupOfGamma_iff Fact.out).mp π.2 with ⟨g, hg⟩
  have hpi : π = ⟨(γ g).affineMap g,
      Holomorph.affineMap_mem_regularSubgroupOfGamma Fact.out g⟩ := Subtype.ext hg.symm
  rw [hpi]
  apply MulOpposite.unop_injective
  rw [mulEquivRegularSubgroup_symm_apply_val, MulOpposite.unop_op]
  simp [MulAut.affineMap_apply]

/-- Canonical bijection between
`Holomorph.rightHolomorph G ⧸ Holomorph.autSubgroupRightHolomorph G` and `GammaCircleGroup γ`,
sending `⟦w⟧ ↦ of (w 1)`. -/
def leftCosetEquiv :
    Holomorph.rightHolomorph G ⧸ Holomorph.autSubgroupRightHolomorph G ≃ GammaCircleGroup γ where
  toFun := Quotient.lift (fun w : Holomorph.rightHolomorph G ↦ of ((w : Equiv.Perm G) 1))
    fun w₁ w₂ hrel ↦ by
      rcases Holomorph.mem_autSubgroupRightHolomorph_iff.mp
        (QuotientGroup.leftRel_apply.mp hrel) with ⟨α, hα⟩
      apply ext
      have h1 : ((w₁⁻¹ * w₂ : Holomorph.rightHolomorph G) : Equiv.Perm G) 1 = 1 := by
        rw [← hα]; exact map_one α
      simpa [Equiv.Perm.mul_apply] using (congrArg (w₁ : Equiv.Perm G) h1).symm
  invFun x := QuotientGroup.mk ⟨(γ x.val).affineMap x.val,
    Holomorph.affineMap_mem_rightHolomorph (γ x.val) x.val⟩
  left_inv q := by
    rcases QuotientGroup.mk_surjective q with ⟨w, rfl⟩
    apply QuotientGroup.eq.mpr
    rw [Holomorph.mem_autSubgroupRightHolomorph_iff]
    rcases Holomorph.mem_rightHolomorph_iff.mp w.2 with ⟨g, α, hw⟩
    have hw1 : (w : Equiv.Perm G) 1 = g := by simp [hw, MulAut.affineMap_apply]
    refine ⟨(γ g)⁻¹ * α, ?_⟩
    change MulAut.toPerm G ((γ g)⁻¹ * α) =
      ((γ ((w : Equiv.Perm G) 1)).affineMap ((w : Equiv.Perm G) 1))⁻¹ * (w : Equiv.Perm G)
    rw [hw1, ← MulAut.affineMap_one_right ((γ g)⁻¹ * α)]
    ext x
    rw [Equiv.Perm.mul_apply, hw, MulAut.affineMap_inv]
    simp [MulAut.affineMap_apply]; rfl
  right_inv x := ext (by simp [MulAut.affineMap_apply])

/-- Definitional unfolding of `GammaCircleGroup.leftCosetEquiv`. -/
theorem leftCosetEquiv_def :
    leftCosetEquiv γ =
      { toFun := Quotient.lift (fun w : Holomorph.rightHolomorph G ↦ of ((w : Equiv.Perm G) 1))
          fun w₁ w₂ hrel ↦ by
            rcases Holomorph.mem_autSubgroupRightHolomorph_iff.mp
              (QuotientGroup.leftRel_apply.mp hrel) with ⟨α, hα⟩
            apply ext
            have h1 : ((w₁⁻¹ * w₂ : Holomorph.rightHolomorph G) : Equiv.Perm G) 1 = 1 := by
              rw [← hα]; exact map_one α
            simpa [Equiv.Perm.mul_apply] using (congrArg (w₁ : Equiv.Perm G) h1).symm
        invFun := fun x ↦ QuotientGroup.mk ⟨(γ x.val).affineMap x.val,
          Holomorph.affineMap_mem_rightHolomorph (γ x.val) x.val⟩
        left_inv := fun q ↦ by
          rcases QuotientGroup.mk_surjective q with ⟨w, rfl⟩
          apply QuotientGroup.eq.mpr
          rw [Holomorph.mem_autSubgroupRightHolomorph_iff]
          rcases Holomorph.mem_rightHolomorph_iff.mp w.2 with ⟨g, α, hw⟩
          have hw1 : (w : Equiv.Perm G) 1 = g := by simp [hw, MulAut.affineMap_apply]
          refine ⟨(γ g)⁻¹ * α, ?_⟩
          change MulAut.toPerm G ((γ g)⁻¹ * α) =
            ((γ (Quotient.lift (fun w : Holomorph.rightHolomorph G ↦ of ((w : Equiv.Perm G) 1))
              _ (QuotientGroup.mk w)).val).affineMap
              (Quotient.lift (fun w : Holomorph.rightHolomorph G ↦ of ((w : Equiv.Perm G) 1))
                _ (QuotientGroup.mk w)).val)⁻¹ * (w : Equiv.Perm G)
          change MulAut.toPerm G ((γ g)⁻¹ * α) =
            ((γ ((w : Equiv.Perm G) 1)).affineMap ((w : Equiv.Perm G) 1))⁻¹ * (w : Equiv.Perm G)
          rw [hw1, ← MulAut.affineMap_one_right ((γ g)⁻¹ * α)]
          ext x
          rw [Equiv.Perm.mul_apply, hw, MulAut.affineMap_inv]
          simp [MulAut.affineMap_apply]; rfl
        right_inv := fun x ↦ ext (by simp [MulAut.affineMap_apply]) } := by rfl

/-- Evaluation of `GammaCircleGroup.leftCosetEquiv` on a coset representative. -/
@[simp, grind =]
theorem leftCosetEquiv_mk (w : Holomorph.rightHolomorph G) :
    leftCosetEquiv γ (QuotientGroup.mk w) = of ((w : Equiv.Perm G) 1) := by rfl

/-- Evaluation of `(GammaCircleGroup.leftCosetEquiv γ).symm`. -/
@[simp, grind =]
theorem leftCosetEquiv_symm_apply (x : GammaCircleGroup γ) :
    (leftCosetEquiv γ).symm x =
      QuotientGroup.mk ⟨(γ x.val).affineMap x.val,
        Holomorph.affineMap_mem_rightHolomorph (γ x.val) x.val⟩ := by rfl

/-- Left translation by `u : Holomorph.rightHolomorph G` on the left coset space corresponds via
`leftCosetEquiv` to the permutation action of `u` on `G`. -/
theorem leftCosetEquiv_smul (u : Holomorph.rightHolomorph G)
    (q : Holomorph.rightHolomorph G ⧸ Holomorph.autSubgroupRightHolomorph G) :
    leftCosetEquiv γ (u • q) = of ((u : Equiv.Perm G) (leftCosetEquiv γ q).val) := by
  rcases QuotientGroup.mk_surjective q with ⟨w, rfl⟩
  change leftCosetEquiv γ (QuotientGroup.mk (u * w)) = _
  simp [leftCosetEquiv_mk, Equiv.Perm.mul_apply]

/-- Restricting the left action on `leftCosetEquiv` to the regular subgroup `N` corresponds to
right multiplication in `GammaCircleGroup γ`. -/
theorem leftCosetEquiv_smul_regularSubgroup [Fact (Holomorph.IsGammaFunEq γ)] (g : G)
    (q : Holomorph.rightHolomorph G ⧸ Holomorph.autSubgroupRightHolomorph G) :
    leftCosetEquiv γ
      ((⟨(γ g).affineMap g, Holomorph.affineMap_mem_rightHolomorph (γ g) g⟩ :
        Holomorph.rightHolomorph G) • q) = leftCosetEquiv γ q * of g := by
  rw [leftCosetEquiv_smul]
  apply ext
  simp [MulAut.affineMap_apply]

end Correspondence

end GammaCircleGroup

/-! ### 3. Conjugation and inversion duality -/

section ConjAndInvGamma

variable {G : Type*} [Group G]

/-- Conjugated gamma function `conjGamma α γ g = α * γ (α.symm g) * α⁻¹`. -/
def conjGamma (α : MulAut G) (γ : G → MulAut G) (g : G) : MulAut G :=
  α * γ (α.symm g) * α⁻¹

/-- Definitional unfolding of `Holomorph.conjGamma`. -/
theorem conjGamma_def (α : MulAut G) (γ : G → MulAut G) :
    conjGamma α γ = fun g ↦ α * γ (α.symm g) * α⁻¹ := by rfl

/-- Evaluation of `Holomorph.conjGamma`. -/
@[simp, grind =] theorem conjGamma_apply (α : MulAut G) (γ : G → MulAut G) (g : G) :
    conjGamma α γ g = α * γ (α.symm g) * α⁻¹ := by rfl

/-- Conjugation by `1 : MulAut G` fixes every `γ : G → MulAut G`. -/
@[simp] theorem conjGamma_one (γ : G → MulAut G) : conjGamma (1 : MulAut G) γ = γ := by
  ext g x; rfl

/-- Conjugation action of `MulAut G` on maps `G → MulAut G` is associative. -/
theorem conjGamma_mul (α β : MulAut G) (γ : G → MulAut G) :
    conjGamma (α * β) γ = conjGamma α (conjGamma β γ) := by
  ext g x
  change (α * β) ((γ (β.symm (α.symm g))) ((β.symm (α.symm x)))) =
    α ((β * γ (β.symm (α.symm g)) * β⁻¹) (α.symm x))
  simp [MulAut.mul_apply]

/-- Conjugating a gamma function preserves `IsGammaFunEq`. -/
theorem isGammaFunEq_conjGamma {γ : G → MulAut G} (hγ : IsGammaFunEq γ) (α : MulAut G) :
    IsGammaFunEq (conjGamma α γ) := by
  intro g h
  have heq := hγ (α.symm g) (α.symm h)
  have harg : α.symm ((conjGamma α γ h) g * h) = (γ (α.symm h)) (α.symm g) * α.symm h := by
    simp [conjGamma_apply, map_mul]
  rw [conjGamma_apply, harg, heq]; simp only [conjGamma_apply, mul_assoc]
  congr 2; simp [← mul_assoc]

/-- Conjugating `regularSubgroupOfGamma γ hγ` by `MulAut.toPerm G α` yields the regular subgroup
associated with `conjGamma α γ`. -/
theorem regularSubgroupOfGamma_conjGamma (α : MulAut G) {γ : G → MulAut G} (hγ : IsGammaFunEq γ) :
    (regularSubgroupOfGamma γ hγ).map (MulAut.conj (MulAut.toPerm G α)).toMonoidHom =
      regularSubgroupOfGamma (conjGamma α γ) (isGammaFunEq_conjGamma hγ α) := by
  ext π; simp only [Subgroup.mem_map, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    mem_regularSubgroupOfGamma_iff]
  refine ⟨?_, fun ⟨g, hg⟩ ↦ ?_⟩
  · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
    exact ⟨α g, by rw [conj_toPerm_affineMap, conjGamma_apply, α.symm_apply_apply]⟩
  · exact ⟨(γ (α.symm g)).affineMap (α.symm g), ⟨α.symm g, rfl⟩, by
      rw [conj_toPerm_affineMap, α.apply_symm_apply, ← hg, conjGamma_apply]⟩

/-- Inverted gamma function `invGamma γ g = MulAut.conj g * γ g⁻¹`. -/
def invGamma (γ : G → MulAut G) (g : G) : MulAut G := MulAut.conj g * γ g⁻¹

/-- Definitional unfolding of `Holomorph.invGamma`. -/
theorem invGamma_def (γ : G → MulAut G) :
    invGamma γ = fun g ↦ MulAut.conj g * γ g⁻¹ := by rfl

/-- Evaluation of `Holomorph.invGamma`. -/
@[simp, grind =] theorem invGamma_apply (γ : G → MulAut G) (g : G) :
    invGamma γ g = MulAut.conj g * γ g⁻¹ := by rfl

/-- Applying `Holomorph.invGamma` twice recovers `γ`. -/
@[simp] theorem invGamma_invGamma (γ : G → MulAut G) : invGamma (invGamma γ) = γ := by
  funext g; simp only [invGamma_apply, inv_inv, ← mul_assoc]
  rw [← map_mul, mul_inv_cancel, map_one, one_mul]

/-- The inverted gamma function `invGamma γ` satisfies `IsGammaFunEq` whenever `γ` does. -/
theorem isGammaFunEq_invGamma {γ : G → MulAut G} (hγ : IsGammaFunEq γ) :
    IsGammaFunEq (invGamma γ) := by
  intro g h
  have hmul : (invGamma γ h) g * h = h * (γ h⁻¹) g := by
    simp [invGamma_apply, MulAut.conj_apply, mul_assoc]
  have hinv : (h * (γ h⁻¹) g)⁻¹ = (γ h⁻¹) g⁻¹ * h⁻¹ := by rw [mul_inv_rev, ← map_inv]
  have hconj : MulAut.conj ((γ h⁻¹) g) * γ h⁻¹ = γ h⁻¹ * MulAut.conj g := by
    ext x; simp [MulAut.conj_apply]
  rw [invGamma_apply, hmul, hinv, hγ g⁻¹ h⁻¹, map_mul, mul_assoc (MulAut.conj h),
    ← mul_assoc (MulAut.conj ((γ h⁻¹) g)), hconj]
  simp [invGamma_apply, mul_assoc]

/-- Conjugating `regularSubgroupOfGamma γ hγ` by `Equiv.inv G` yields
`regularSubgroupOfGamma (invGamma γ)`. -/
theorem regularSubgroupOfGamma_invGamma {γ : G → MulAut G} (hγ : IsGammaFunEq γ) :
    (regularSubgroupOfGamma γ hγ).map (MulAut.conj (Equiv.inv G)).toMonoidHom =
      regularSubgroupOfGamma (invGamma γ) (isGammaFunEq_invGamma hγ) := by
  ext π; simp only [Subgroup.mem_map, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    mem_regularSubgroupOfGamma_iff]
  refine ⟨?_, fun ⟨g, hg⟩ ↦ ?_⟩
  · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
    exact ⟨g⁻¹, by rw [conj_inv_affineMap, invGamma_apply, inv_inv]⟩
  · exact ⟨(γ g⁻¹).affineMap g⁻¹, ⟨g⁻¹, rfl⟩, by
      rw [conj_inv_affineMap, inv_inv, ← hg, invGamma_apply]⟩

end ConjAndInvGamma

namespace GammaCircleGroup

section ConjAndInvEquiv

variable {G : Type*} [Group G] (γ : G → MulAut G) [Fact (Holomorph.IsGammaFunEq γ)]

/-- Automorphism conjugation isomorphism `GammaCircleGroup γ ≃* GammaCircleGroup (conjGamma α γ)`.
-/
def conjMulEquiv (α : MulAut G) :
    @MulEquiv (GammaCircleGroup γ) (GammaCircleGroup (Holomorph.conjGamma α γ))
      (instGroup γ).toMul
      (@instGroup G _ (Holomorph.conjGamma α γ)
        ⟨Holomorph.isGammaFunEq_conjGamma Fact.out α⟩).toMul :=
  @MulEquiv.mk (GammaCircleGroup γ) (GammaCircleGroup (Holomorph.conjGamma α γ))
    (instGroup γ).toMul
    (@instGroup G _ (Holomorph.conjGamma α γ)
      ⟨Holomorph.isGammaFunEq_conjGamma Fact.out α⟩).toMul
    { toFun := fun x ↦ of (α x.val)
      invFun := fun x ↦ of (α.symm x.val)
      left_inv := fun x ↦ ext (α.symm_apply_apply x.val)
      right_inv := fun x ↦ ext (α.apply_symm_apply x.val) }
    (fun x y ↦ ext (by simp [Holomorph.conjGamma_apply, map_mul]))

/-- Definitional unfolding of `GammaCircleGroup.conjMulEquiv`. -/
theorem conjMulEquiv_def (α : MulAut G) :
    conjMulEquiv γ α =
      @MulEquiv.mk (GammaCircleGroup γ) (GammaCircleGroup (Holomorph.conjGamma α γ))
        (instGroup γ).toMul
        (@instGroup G _ (Holomorph.conjGamma α γ)
          ⟨Holomorph.isGammaFunEq_conjGamma Fact.out α⟩).toMul
        { toFun := fun x ↦ of (α x.val)
          invFun := fun x ↦ of (α.symm x.val)
          left_inv := fun x ↦ ext (α.symm_apply_apply x.val)
          right_inv := fun x ↦ ext (α.apply_symm_apply x.val) }
        (fun x y ↦ ext (by simp [Holomorph.conjGamma_apply, map_mul])) := by rfl

/-- Evaluation of `GammaCircleGroup.conjMulEquiv`. -/
@[simp, grind =]
theorem conjMulEquiv_apply (α : MulAut G) (x : GammaCircleGroup γ) :
    conjMulEquiv γ α x = of (α x.val) := by rfl

/-- Evaluation of `(GammaCircleGroup.conjMulEquiv γ α).symm`. -/
@[simp, grind =]
theorem conjMulEquiv_symm_apply (α : MulAut G)
    (x : GammaCircleGroup (Holomorph.conjGamma α γ)) :
    (@MulEquiv.symm _ _ (instGroup γ).toMul
      (@instGroup G _ _ ⟨Holomorph.isGammaFunEq_conjGamma Fact.out α⟩).toMul
      (conjMulEquiv γ α)) x = of (α.symm x.val) := by
  apply EquivLike.injective (conjMulEquiv γ α)
  rw [@MulEquiv.apply_symm_apply _ _ (instGroup γ).toMul
      (@instGroup G _ _ ⟨Holomorph.isGammaFunEq_conjGamma Fact.out α⟩).toMul,
    conjMulEquiv_apply]
  exact ext (α.apply_symm_apply x.val).symm

/-- Inversion isomorphism `GammaCircleGroup γ ≃* GammaCircleGroup (invGamma γ)` sending
`of g ↦ of g⁻¹`. -/
def invMulEquiv :
    @MulEquiv (GammaCircleGroup γ) (GammaCircleGroup (Holomorph.invGamma γ))
      (instGroup γ).toMul
      (@instGroup G _ (Holomorph.invGamma γ) ⟨Holomorph.isGammaFunEq_invGamma Fact.out⟩).toMul :=
  @MulEquiv.mk (GammaCircleGroup γ) (GammaCircleGroup (Holomorph.invGamma γ))
    (instGroup γ).toMul
    (@instGroup G _ (Holomorph.invGamma γ) ⟨Holomorph.isGammaFunEq_invGamma Fact.out⟩).toMul
    { toFun := fun x ↦ of x.val⁻¹
      invFun := fun x ↦ of x.val⁻¹
      left_inv := fun x ↦ ext (inv_inv x.val)
      right_inv := fun x ↦ ext (inv_inv x.val) }
    (fun x y ↦ ext (by simp [Holomorph.invGamma_apply, mul_assoc]))

/-- Definitional unfolding of `GammaCircleGroup.invMulEquiv`. -/
theorem invMulEquiv_def :
    invMulEquiv γ =
      @MulEquiv.mk (GammaCircleGroup γ) (GammaCircleGroup (Holomorph.invGamma γ))
        (instGroup γ).toMul
        (@instGroup G _ (Holomorph.invGamma γ)
          ⟨Holomorph.isGammaFunEq_invGamma Fact.out⟩).toMul
        { toFun := fun x ↦ of x.val⁻¹
          invFun := fun x ↦ of x.val⁻¹
          left_inv := fun x ↦ ext (inv_inv x.val)
          right_inv := fun x ↦ ext (inv_inv x.val) }
        (fun x y ↦ ext (by simp [Holomorph.invGamma_apply, mul_assoc])) := by rfl

/-- Evaluation of `GammaCircleGroup.invMulEquiv`. -/
@[simp, grind =]
theorem invMulEquiv_apply (x : GammaCircleGroup γ) :
    invMulEquiv γ x = of x.val⁻¹ := by rfl

/-- Evaluation of `(GammaCircleGroup.invMulEquiv γ).symm`. -/
@[simp, grind =]
theorem invMulEquiv_symm_apply (x : GammaCircleGroup (Holomorph.invGamma γ)) :
    (@MulEquiv.symm _ _ (instGroup γ).toMul
      (@instGroup G _ _ ⟨Holomorph.isGammaFunEq_invGamma Fact.out⟩).toMul
      (invMulEquiv γ)) x = of x.val⁻¹ := by
  apply EquivLike.injective (invMulEquiv γ)
  rw [@MulEquiv.apply_symm_apply _ _ (instGroup γ).toMul
      (@instGroup G _ _ ⟨Holomorph.isGammaFunEq_invGamma Fact.out⟩).toMul,
    invMulEquiv_apply]
  exact ext (inv_inv x.val).symm

end ConjAndInvEquiv

end GammaCircleGroup

namespace GammaSkewRightBrace

/-- Skew right brace isomorphism `GammaSkewRightBrace γ ≃ GammaSkewRightBrace (conjGamma α γ)`
induced by `α : MulAut G`. -/
def conjEquiv {G : Type*} [Group G] (γ : G → MulAut G) [Fact (Holomorph.IsGammaFunEq γ)]
    (α : MulAut G) :
    @SkewRightBraceEquiv (GammaSkewRightBrace γ)
      (GammaSkewRightBrace (Holomorph.conjGamma α γ)) (instSkewRightBrace γ)
      (@instSkewRightBrace G _ (Holomorph.conjGamma α γ)
        ⟨Holomorph.isGammaFunEq_conjGamma Fact.out α⟩) :=
  @SkewRightBraceEquiv.mk (GammaSkewRightBrace γ)
    (GammaSkewRightBrace (Holomorph.conjGamma α γ)) (instSkewRightBrace γ)
    (@instSkewRightBrace G _ (Holomorph.conjGamma α γ)
      ⟨Holomorph.isGammaFunEq_conjGamma Fact.out α⟩)
    { toFun := fun x ↦ of (α x.val)
      invFun := fun x ↦ of (α.symm x.val)
      left_inv := fun x ↦ ext (α.symm_apply_apply x.val)
      right_inv := fun x ↦ ext (α.apply_symm_apply x.val)
      map_add' := fun x y ↦ ext (by rw [val_add, val_of, val_add, val_of, map_mul]) }
    (fun x y ↦ ext (by
      rw [val_of, val_mul, @val_mul _ _ _ ⟨Holomorph.isGammaFunEq_conjGamma Fact.out α⟩,
        val_of, val_of, Holomorph.conjGamma_apply, map_mul]
      simp))

/-- Definitional unfolding of `GammaSkewRightBrace.conjEquiv`. -/
theorem conjEquiv_def {G : Type*} [Group G] (γ : G → MulAut G) [Fact (Holomorph.IsGammaFunEq γ)]
    (α : MulAut G) :
    conjEquiv γ α =
      @SkewRightBraceEquiv.mk (GammaSkewRightBrace γ)
        (GammaSkewRightBrace (Holomorph.conjGamma α γ)) (instSkewRightBrace γ)
        (@instSkewRightBrace G _ (Holomorph.conjGamma α γ)
          ⟨Holomorph.isGammaFunEq_conjGamma Fact.out α⟩)
        { toFun := fun x ↦ of (α x.val)
          invFun := fun x ↦ of (α.symm x.val)
          left_inv := fun x ↦ ext (α.symm_apply_apply x.val)
          right_inv := fun x ↦ ext (α.apply_symm_apply x.val)
          map_add' := fun x y ↦ ext (by rw [val_add, val_of, val_add, val_of, map_mul]) }
        (fun x y ↦ ext (by
          rw [val_of, val_mul, @val_mul _ _ _ ⟨Holomorph.isGammaFunEq_conjGamma Fact.out α⟩,
            val_of, val_of, Holomorph.conjGamma_apply, map_mul]
          simp)) := by rfl

/-- Evaluation of `GammaSkewRightBrace.conjEquiv`. -/
@[simp, grind =]
theorem conjEquiv_apply {G : Type*} [Group G] (γ : G → MulAut G) [Fact (Holomorph.IsGammaFunEq γ)]
    (α : MulAut G) (x : GammaSkewRightBrace γ) :
    conjEquiv γ α x = of (α x.val) := by rfl

/-- Evaluation of `(GammaSkewRightBrace.conjEquiv γ α).symm`. -/
@[simp, grind =]
theorem conjEquiv_symm_apply {G : Type*} [Group G] (γ : G → MulAut G)
    [Fact (Holomorph.IsGammaFunEq γ)] (α : MulAut G)
    (x : GammaSkewRightBrace (Holomorph.conjGamma α γ)) :
    (@SkewRightBraceEquiv.symm _ _ (instSkewRightBrace γ)
      (@instSkewRightBrace G _ _ ⟨Holomorph.isGammaFunEq_conjGamma Fact.out α⟩)
      (conjEquiv γ α)) x = of (α.symm x.val) := by
  apply EquivLike.injective (conjEquiv γ α)
  rw [@SkewRightBraceEquiv.apply_symm_apply _ _ (instSkewRightBrace γ)
      (@instSkewRightBrace G _ _ ⟨Holomorph.isGammaFunEq_conjGamma Fact.out α⟩),
    conjEquiv_apply]
  exact ext (α.apply_symm_apply x.val).symm

end GammaSkewRightBrace

end Holomorph
