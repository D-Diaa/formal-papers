module

public import Mathlib.Algebra.Group.Action.Hom
import Mathlib.CategoryTheory.ConcreteCategory.Forget
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Category.TopCat.Basic

/-!
# Binary Group Actions and Bi-Equivariant Maps

This module lays the algebraic, topological, and categorical foundations for binary group and monoid
actions and continuous bi-equivariant maps. A binary action of a monoid `G` on a set `X` assigns to
each `(g, x, x') : G × X × X` a point `PaperLib.BinaryAction.bact g x x'` satisfying
`bact 1 x x' = x'` and `bact (g * h) x x' = bact g x (bact h x x')` with the base point `x` held
fixed. When `G` and `X` are topological spaces making this ternary map jointly continuous
(`PaperLib.ContinuousBinaryAction G X`), binary `G`-spaces and continuous bi-equivariant maps
(`PaperLib.BinaryActionHom G X Y`) form a concrete category `PaperLib.BinaryTopCat G`.

## Main definitions

- `PaperLib.BinaryAction`, `PaperLib.BinaryAction.bact`, `PaperLib.BinaryAction.leftMulAction`:
  binary monoid and group actions and their fixed-base left actions.
- `PaperLib.ContinuousBinaryAction`, `PaperLib.BinaryAction.leftHomeomorph`: joint continuity of
  binary actions and left-action homeomorphisms.
- `PaperLib.IsDistributiveBinaryAction`: distributivity
  `bact g (bact h x x') (bact h x x'') = bact h x (bact g x' x'')`.
- `PaperLib.BinaryAction.trivial`, `PaperLib.BinaryAction.ofMulAction`,
  `PaperLib.BinaryAction.affineCenter`, `PaperLib.BinaryAction.compHom`,
  `PaperLib.BinaryAction.restrictSubmonoid`, `PaperLib.BinaryAction.restrictSubgroup`,
  `PaperLib.BinaryAction.instProd`: standard binary action constructions.
- `PaperLib.IsBiEquivariant`, `PaperLib.BinaryActionHom`: continuous bi-equivariant maps with
  `FunLike`, `ContinuousMapClass`, identity, composition, unary embedding
  `PaperLib.BinaryActionHom.ofMulActionHom`, and homomorphism restriction
  `PaperLib.BinaryActionHom.compHom`.
- `PaperLib.binarySaturation`, `PaperLib.IsBiInvariant`, `PaperLib.BinarySubspace`: binary
  saturation `G(A, A)`, bi-invariant subsets, and bundled bi-invariant subspaces inheriting binary
  and distributive structures.
- `PaperLib.BinaryTopCat`, `PaperLib.BinaryTopCat.forgetToTopCat`,
  `PaperLib.BinaryTopCat.restrictFunctor`, `PaperLib.BinaryTopCat.restrictSubgroupFunctor`: the
  category of continuous binary `G`-spaces and its forgetful and restriction functors.

## Main results

- `PaperLib.BinaryAction.one_bact`, `PaperLib.BinaryAction.mul_bact`,
  `PaperLib.BinaryAction.bact_bact`, `PaperLib.BinaryAction.inv_bact_bact`,
  `PaperLib.BinaryAction.bact_inv_bact`, `PaperLib.BinaryAction.bact_dist`: core algebraic and
  distributivity laws for binary actions.
- `PaperLib.BinaryAction.continuous_bact`, `PaperLib.BinaryAction.continuous_diag_bact`: joint and
  diagonal continuity of continuous binary actions.
- `PaperLib.isBiInvariant_iff_binarySaturation_eq`: characterization of bi-invariance via
  saturation `G(A, A) = A`.
- `PaperLib.BinaryAction.affineCenter_not_ofMulAction_real`: concrete distributive continuous
  affine-centered binary action on `ℝ` not induced by any unary action.

## References

- P. S. Gevorgyan, *On binary G-spaces*, Mathematical Notes 96 (2014), no. 3–4, 600–602,
  DOI `10.1134/s0001434614090351`.
- P. S. Gevorgyan, *Groups of binary operations and binary G-spaces*, Topology and its Applications
  201 (2016), 18–28, DOI `10.1016/j.topol.2015.12.024`.
- G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press, New York, 1972,
  DOI `10.1016/s0079-8169(08)x6007-6`.
- T. tom Dieck, *Transformation Groups*, Walter de Gruyter, Berlin, 1987,
  DOI `10.1515/9783110858372`.
-/

public section

namespace PaperLib

open CategoryTheory Set Topology

section BinaryActionDefs

/-- A **binary action** of a monoid `G` on a type `X` assigns to each `g : G` and base point
`x : X` a left action `x' ↦ bact g x x'`. -/
class BinaryAction (G : Type*) (X : Type*) [Monoid G] where
  /-- The ternary binary-action map `(g, x, x') ↦ g(x, x')`. -/
  bact : G → X → X → X
  /-- The monoid identity acts trivially in the second spatial argument. -/
  one_bact' : ∀ x x' : X, bact 1 x x' = x'
  /-- Multiplication in `G` corresponds to composition with the base point held fixed. -/
  mul_bact' : ∀ (g h : G) (x x' : X), bact (g * h) x x' = bact g x (bact h x x')

/-- Joint continuity of a binary action `G × X × X → X`. -/
class ContinuousBinaryAction (G : Type*) (X : Type*) [Monoid G] [TopologicalSpace G]
    [TopologicalSpace X] [BinaryAction G X] : Prop where
  /-- The ternary map `(g, x, x') ↦ bact g x x'` is jointly continuous. -/
  continuous_bact : Continuous (fun q : G × X × X ↦ BinaryAction.bact q.1 q.2.1 q.2.2)

/-- Distributivity of a binary action:
`g(h(x, x'), h(x, x'')) = h(x, g(x', x''))` for all `g, h : G` and `x, x', x'' : X`. -/
class IsDistributiveBinaryAction (G : Type*) (X : Type*) [Monoid G] [BinaryAction G X] :
    Prop where
  /-- Distributivity identity
  `bact g (bact h x x') (bact h x x'') = bact h x (bact g x' x'')`. -/
  bact_dist : ∀ (g h : G) (x x' x'' : X),
    BinaryAction.bact g (BinaryAction.bact h x x') (BinaryAction.bact h x x'') =
      BinaryAction.bact h x (BinaryAction.bact g x' x'')

end BinaryActionDefs

namespace BinaryAction

section Monoid

variable {G : Type*} {X : Type*} [Monoid G] [BinaryAction G X]

@[simp]
theorem one_bact (x x' : X) : bact (1 : G) x x' = x' :=
  one_bact' x x'

/-- Associativity of a binary action with the base point held fixed. -/
theorem mul_bact (g h : G) (x x' : X) :
    bact (g * h) x x' = bact g x (bact h x x') :=
  mul_bact' g h x x'

/-- Reassociated composition form of `BinaryAction.mul_bact`. -/
theorem bact_bact (g h : G) (x x' : X) :
    bact g x (bact h x x') = bact (g * h) x x' :=
  (mul_bact g h x x').symm

/-- Distributivity identity for an `IsDistributiveBinaryAction` instance. -/
theorem bact_dist [IsDistributiveBinaryAction G X] (g h : G) (x x' x'' : X) :
    bact g (bact h x x') (bact h x x'') = bact h x (bact g x' x'') :=
  IsDistributiveBinaryAction.bact_dist g h x x' x''

end Monoid

section LeftAction

/-- Holding the base point `x : X` fixed turns a binary `G`-action into a left unary `MulAction`
of `G` on `X`. -/
@[expose, implicit_reducible]
def leftMulAction (G : Type*) {X : Type*} [Monoid G] [BinaryAction G X] (x : X) :
    MulAction G X where
  smul g x' := bact g x x'
  one_smul := one_bact x
  mul_smul g h x' := mul_bact g h x x'

@[simp]
theorem leftMulAction_smul (G : Type*) {X : Type*} [Monoid G] [BinaryAction G X]
    (x : X) (g : G) (x' : X) :
    @SMul.smul G X (leftMulAction G x).toSMul g x' = bact g x x' :=
  rfl

end LeftAction

section Group

variable {G : Type*} {X : Type*} [Group G] [BinaryAction G X]

@[simp]
theorem inv_bact_bact (g : G) (x x' : X) : bact g⁻¹ x (bact g x x') = x' := by
  rw [bact_bact, inv_mul_cancel, one_bact]

@[simp]
theorem bact_inv_bact (g : G) (x x' : X) : bact g x (bact g⁻¹ x x') = x' := by
  rw [bact_bact, mul_inv_cancel, one_bact]

/-- Cancellation equivalence for the fixed-base left action of a group. -/
theorem eq_bact_iff_inv_bact_eq (g : G) (x x' y : X) :
    y = bact g x x' ↔ bact g⁻¹ x y = x' :=
  ⟨fun h ↦ by subst h; simp, fun h ↦ by subst h; simp⟩

end Group

section Continuity

variable {G : Type*} {X : Type*} [Monoid G] [TopologicalSpace G] [TopologicalSpace X]
  [BinaryAction G X] [ContinuousBinaryAction G X]

/-- Joint continuity of a binary action as a map on `G × X × X`. -/
@[fun_prop]
theorem continuous_bact :
    Continuous (fun q : G × X × X ↦ bact q.1 q.2.1 q.2.2) :=
  ContinuousBinaryAction.continuous_bact

/-- Continuity of `z ↦ bact (f z) (a z) (b z)` for continuous maps into `G` and `X`. -/
@[continuity, fun_prop]
theorem continuous_bact_of_continuous {Y : Type*} [TopologicalSpace Y] {f : Y → G} {a b : Y → X}
    (hf : Continuous f) (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun y ↦ bact (f y) (a y) (b y)) :=
  continuous_bact.comp (hf.prodMk (ha.prodMk hb))

/-- Continuity of the diagonal binary action `(g, x) ↦ bact g x x`. -/
@[continuity, fun_prop]
theorem continuous_diag_bact : Continuous (fun p : G × X ↦ bact p.1 p.2 p.2) :=
  continuous_bact_of_continuous continuous_fst continuous_snd continuous_snd

/-- Continuity in the second spatial argument for fixed `g : G` and `x : X`. -/
@[continuity, fun_prop]
theorem continuous_bact_right (g : G) (x : X) : Continuous (fun x' : X ↦ bact g x x') :=
  continuous_bact_of_continuous continuous_const continuous_const continuous_id

/-- Continuity of the diagonal translation `x ↦ bact g x x` for each fixed `g : G`. -/
@[continuity, fun_prop]
theorem continuous_diag_bact_left (g : G) : Continuous (fun x : X ↦ bact g x x) :=
  continuous_bact_of_continuous continuous_const continuous_id continuous_id

end Continuity

section GroupContinuity

variable {G : Type*} {X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [BinaryAction G X] [ContinuousBinaryAction G X]

/-- For a group `G` and fixed `g : G`, `x : X`, the transformation `x' ↦ bact g x x'` is a
homeomorphism `X ≃ₜ X` with inverse `x' ↦ bact g⁻¹ x x'`. -/
@[expose] def leftHomeomorph (g : G) (x : X) : X ≃ₜ X where
  toFun := bact g x
  invFun := bact g⁻¹ x
  left_inv x' := inv_bact_bact g x x'
  right_inv x' := bact_inv_bact g x x'
  continuous_toFun := continuous_bact_right g x
  continuous_invFun := continuous_bact_right g⁻¹ x

@[simp]
theorem leftHomeomorph_apply (g : G) (x x' : X) : leftHomeomorph g x x' = bact g x x' :=
  rfl

@[simp]
theorem leftHomeomorph_symm_apply (g : G) (x x' : X) :
    (leftHomeomorph g x).symm x' = bact g⁻¹ x x' :=
  rfl

end GroupContinuity

section Constructions

/-- The **trivial binary action** `bact g x x' := x'` of a monoid `G` on `X`. -/
@[expose, implicit_reducible]
def trivial (G X : Type*) [Monoid G] : BinaryAction G X where
  bact _ _ x' := x'
  one_bact' _ _ := rfl
  mul_bact' _ _ _ _ := rfl

@[simp]
theorem bact_trivial (G X : Type*) [Monoid G] (g : G) (x x' : X) :
    @bact G X _ (trivial G X) g x x' = x' :=
  rfl

/-- The trivial binary action is jointly continuous. -/
theorem continuousBinaryAction_trivial (G X : Type*) [Monoid G] [TopologicalSpace G]
    [TopologicalSpace X] :
    @ContinuousBinaryAction G X _ _ _ (trivial G X) :=
  let _ := trivial G X
  ⟨show Continuous (fun q : G × X × X ↦ q.2.2) from continuous_snd.comp continuous_snd⟩

/-- The trivial binary action is distributive. -/
theorem isDistributiveBinaryAction_trivial (G X : Type*) [Monoid G] :
    @IsDistributiveBinaryAction G X _ (trivial G X) :=
  let _ := trivial G X
  ⟨fun _ _ _ _ _ ↦ rfl⟩

/-- The **unary-induced binary action** `bact g x x' := g • x'` generated by a left `MulAction`. -/
@[expose, implicit_reducible]
def ofMulAction (G X : Type*) [Monoid G] [MulAction G X] : BinaryAction G X where
  bact g _ x' := g • x'
  one_bact' _ := one_smul G
  mul_bact' g h _ := mul_smul g h

@[simp]
theorem bact_ofMulAction (G X : Type*) [Monoid G] [MulAction G X] (g : G) (x x' : X) :
    @bact G X _ (ofMulAction G X) g x x' = g • x' :=
  rfl

/-- A continuous unary `MulAction` induces a continuous binary action. -/
theorem continuousBinaryAction_ofMulAction (G X : Type*) [Monoid G] [MulAction G X]
    [TopologicalSpace G] [TopologicalSpace X] [ContinuousSMul G X] :
    @ContinuousBinaryAction G X _ _ _ (ofMulAction G X) :=
  let _ := ofMulAction G X
  ⟨continuous_fst.smul (continuous_snd.comp continuous_snd)⟩

/-- A unary `MulAction` whose elementwise transformations commute induces a distributive binary
action. -/
theorem isDistributiveBinaryAction_ofMulAction_of_comm (G X : Type*) [Monoid G] [MulAction G X]
    (hcomm : ∀ (g h : G) (x : X), g • h • x = h • g • x) :
    @IsDistributiveBinaryAction G X _ (ofMulAction G X) :=
  let _ := ofMulAction G X
  ⟨fun g h _ _ x'' ↦ hcomm g h x''⟩

/-- Any unary action of a commutative monoid induces a distributive binary action. -/
theorem isDistributiveBinaryAction_ofMulAction (G X : Type*) [CommMonoid G] [MulAction G X] :
    @IsDistributiveBinaryAction G X _ (ofMulAction G X) :=
  isDistributiveBinaryAction_ofMulAction_of_comm G X fun g h x ↦ by
    rw [← mul_smul, mul_comm, mul_smul]

/-- The **affine centered binary action** `bact g x x' := x + g • (x' - x)` on an additive
commutative group carrying a `DistribMulAction G M`. It is jointly continuous when addition,
subtraction, and scalar multiplication are continuous, and distributive whenever the `G`-scalars
commute pairwise on `M`. -/
@[expose, implicit_reducible]
def affineCenter (G M : Type*) [Monoid G] [AddCommGroup M] [DistribMulAction G M] :
    BinaryAction G M where
  bact g x x' := x + g • (x' - x)
  one_bact' x x' := by simp
  mul_bact' g h x x' := by
    simp only [add_sub_cancel_left, mul_smul]

@[simp]
theorem bact_affineCenter (G M : Type*) [Monoid G] [AddCommGroup M] [DistribMulAction G M]
    (g : G) (x x' : M) :
    @bact G M _ (affineCenter G M) g x x' = x + g • (x' - x) :=
  rfl

/-- Continuity of `BinaryAction.affineCenter` under continuous group and scalar operations. -/
theorem continuousBinaryAction_affineCenter (G M : Type*) [Monoid G] [AddCommGroup M]
    [DistribMulAction G M] [TopologicalSpace G] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [ContinuousSMul G M] :
    @ContinuousBinaryAction G M _ _ _ (affineCenter G M) :=
  let _ := affineCenter G M
  ⟨(continuous_fst.comp continuous_snd).add
    (continuous_fst.smul ((continuous_snd.comp continuous_snd).sub
      (continuous_fst.comp continuous_snd)))⟩

/-- Distributivity of `BinaryAction.affineCenter` when scalar actions of `G` on `M` commute. -/
theorem isDistributiveBinaryAction_affineCenter_of_comm (G M : Type*) [Monoid G] [AddCommGroup M]
    [DistribMulAction G M] (hcomm : ∀ (g h : G) (v : M), g • h • v = h • g • v) :
    @IsDistributiveBinaryAction G M _ (affineCenter G M) :=
  let _ := affineCenter G M
  ⟨fun g h x x' x'' ↦ by
    change (x + h • (x' - x)) + g • ((x + h • (x'' - x)) - (x + h • (x' - x))) =
      x + h • ((x' + g • (x'' - x')) - x)
    have hdiff : (x + h • (x'' - x)) - (x + h • (x' - x)) = h • (x'' - x') := by
      rw [add_sub_add_left_eq_sub, ← smul_sub, sub_sub_sub_cancel_right]
    have hcomm' : g • h • (x'' - x') = h • g • (x'' - x') := hcomm g h (x'' - x')
    have hrhs : (x' + g • (x'' - x')) - x = (x' - x) + g • (x'' - x') := by
      rw [add_sub_right_comm]
    rw [hdiff, hcomm', hrhs, smul_add, add_assoc]⟩

/-- Distributivity of `BinaryAction.affineCenter` for a commutative monoid `G`. -/
theorem isDistributiveBinaryAction_affineCenter (G M : Type*) [CommMonoid G] [AddCommGroup M]
    [DistribMulAction G M] :
    @IsDistributiveBinaryAction G M _ (affineCenter G M) :=
  isDistributiveBinaryAction_affineCenter_of_comm G M fun g h v ↦ by
    rw [← mul_smul, mul_comm, mul_smul]

/-- Concrete non-vacuity and non-unary witness: the sign-unit affine-centered binary action of
`ℝˣ` on `ℝ` (`bact u x x' = x + u • (x' - x)`) is continuous and distributive, yet cannot arise as
`BinaryAction.ofMulAction` from any unary `MulAction ℝˣ ℝ`. -/
theorem affineCenter_not_ofMulAction_real :
    @ContinuousBinaryAction ℝˣ ℝ _ inferInstance inferInstance (affineCenter ℝˣ ℝ) ∧
    @IsDistributiveBinaryAction ℝˣ ℝ _ (affineCenter ℝˣ ℝ) ∧
    ¬ ∃ (inst : MulAction ℝˣ ℝ), affineCenter ℝˣ ℝ = @ofMulAction ℝˣ ℝ _ inst := by
  have : ContinuousSMul ℝˣ ℝ :=
    ⟨(Units.continuous_val.comp continuous_fst).mul continuous_snd⟩
  refine ⟨continuousBinaryAction_affineCenter ℝˣ ℝ,
    isDistributiveBinaryAction_affineCenter ℝˣ ℝ, fun ⟨inst, h⟩ ↦ ?_⟩
  have h1 : @bact ℝˣ ℝ _ (affineCenter ℝˣ ℝ) (-1 : ℝˣ) 0 1 =
      @bact ℝˣ ℝ _ (affineCenter ℝˣ ℝ) (-1 : ℝˣ) 2 1 := by
    rw [h]
    rfl
  simp only [bact_affineCenter, Units.smul_def, Units.val_neg, Units.val_one] at h1
  norm_num at h1

/-- Pullback of a binary `G`-action along a monoid homomorphism `φ : K →* G`. -/
@[expose, implicit_reducible]
def compHom {K G : Type*} (X : Type*) [Monoid K] [Monoid G] (φ : K →* G) [BinaryAction G X] :
    BinaryAction K X where
  bact k x x' := bact (φ k) x x'
  one_bact' x x' := by simp
  mul_bact' k₁ k₂ x x' := by simp [map_mul, mul_bact]

@[simp]
theorem bact_compHom {K G : Type*} (X : Type*) [Monoid K] [Monoid G] (φ : K →* G)
    [BinaryAction G X] (k : K) (x x' : X) :
    @bact K X _ (compHom X φ) k x x' = bact (φ k) x x' :=
  rfl

/-- Pulling back a continuous binary action along a continuous homomorphism yields a continuous
binary action. -/
theorem continuousBinaryAction_compHom {K G : Type*} (X : Type*) [Monoid K] [Monoid G]
    [TopologicalSpace K] [TopologicalSpace G] [TopologicalSpace X] (φ : K →* G)
    (hφ : Continuous φ) [BinaryAction G X] [ContinuousBinaryAction G X] :
    @ContinuousBinaryAction K X _ _ _ (compHom X φ) :=
  let _ := compHom X φ
  ⟨@BinaryAction.continuous_bact G X _ _ _ _ _ |>.comp
    ((hφ.comp continuous_fst).prodMk continuous_snd)⟩

/-- Pulling back a distributive binary action along any monoid homomorphism preserves
distributivity. -/
theorem isDistributiveBinaryAction_compHom {K G : Type*} (X : Type*) [Monoid K] [Monoid G]
    (φ : K →* G) [BinaryAction G X] [IsDistributiveBinaryAction G X] :
    @IsDistributiveBinaryAction K X _ (compHom X φ) :=
  let _ := compHom X φ
  ⟨fun k₁ k₂ x x' x'' ↦ bact_dist (φ k₁) (φ k₂) x x' x''⟩

/-- Restriction of a binary `G`-action to a submonoid `H ≤ G`. -/
@[expose, implicit_reducible]
def restrictSubmonoid {G : Type*} [Monoid G] (H : Submonoid G) (X : Type*) [BinaryAction G X] :
    BinaryAction H X :=
  compHom X H.subtype

@[simp]
theorem bact_restrictSubmonoid {G : Type*} [Monoid G] (H : Submonoid G) (X : Type*)
    [BinaryAction G X] (h : H) (x x' : X) :
    @bact H X _ (restrictSubmonoid H X) h x x' = bact (h : G) x x' :=
  rfl

/-- Continuity of a binary action restricted to a submonoid. -/
theorem continuousBinaryAction_restrictSubmonoid {G : Type*} [Monoid G] (H : Submonoid G)
    (X : Type*) [TopologicalSpace G] [TopologicalSpace X] [BinaryAction G X]
    [ContinuousBinaryAction G X] :
    @ContinuousBinaryAction H X _ _ _ (restrictSubmonoid H X) :=
  continuousBinaryAction_compHom X H.subtype continuous_subtype_val

/-- Restriction of a binary `G`-action to a subgroup `H ≤ G`. -/
@[expose, implicit_reducible]
def restrictSubgroup {G : Type*} [Group G] (H : Subgroup G) (X : Type*) [BinaryAction G X] :
    BinaryAction H X :=
  compHom X H.subtype

@[simp]
theorem bact_restrictSubgroup {G : Type*} [Group G] (H : Subgroup G) (X : Type*)
    [BinaryAction G X] (h : H) (x x' : X) :
    @bact H X _ (restrictSubgroup H X) h x x' = bact (h : G) x x' :=
  rfl

/-- Continuity of a binary action restricted to a subgroup. -/
theorem continuousBinaryAction_restrictSubgroup {G : Type*} [Group G] (H : Subgroup G)
    (X : Type*) [TopologicalSpace G] [TopologicalSpace X] [BinaryAction G X]
    [ContinuousBinaryAction G X] :
    @ContinuousBinaryAction H X _ _ _ (restrictSubgroup H X) :=
  continuousBinaryAction_compHom X H.subtype continuous_subtype_val

/-- Coordinatewise binary action of `G` on a product `X × Y`. -/
instance instProd {G X Y : Type*} [Monoid G] [BinaryAction G X] [BinaryAction G Y] :
    BinaryAction G (X × Y) where
  bact g p p' := (bact g p.1 p'.1, bact g p.2 p'.2)
  one_bact' p p' := Prod.ext (one_bact p.1 p'.1) (one_bact p.2 p'.2)
  mul_bact' g h p p' := Prod.ext (mul_bact g h p.1 p'.1) (mul_bact g h p.2 p'.2)

@[simp]
theorem prod_bact {G X Y : Type*} [Monoid G] [BinaryAction G X] [BinaryAction G Y]
    (g : G) (p p' : X × Y) :
    bact g p p' = (bact g p.1 p'.1, bact g p.2 p'.2) :=
  rfl

/-- Joint continuity of the coordinatewise product binary action. -/
instance instContinuousProd {G X Y : Type*} [Monoid G] [TopologicalSpace G]
    [TopologicalSpace X] [TopologicalSpace Y] [BinaryAction G X] [BinaryAction G Y]
    [ContinuousBinaryAction G X] [ContinuousBinaryAction G Y] :
    ContinuousBinaryAction G (X × Y) where
  continuous_bact :=
    (continuous_bact_of_continuous continuous_fst
      (continuous_fst.comp (continuous_fst.comp continuous_snd))
      (continuous_fst.comp (continuous_snd.comp continuous_snd))).prodMk
    (continuous_bact_of_continuous continuous_fst
      (continuous_snd.comp (continuous_fst.comp continuous_snd))
      (continuous_snd.comp (continuous_snd.comp continuous_snd)))

/-- Distributivity of the coordinatewise product binary action. -/
instance instDistributiveProd {G X Y : Type*} [Monoid G] [BinaryAction G X] [BinaryAction G Y]
    [IsDistributiveBinaryAction G X] [IsDistributiveBinaryAction G Y] :
    IsDistributiveBinaryAction G (X × Y) where
  bact_dist g h p p' p'' :=
    Prod.ext (bact_dist g h p.1 p'.1 p''.1) (bact_dist g h p.2 p'.2 p''.2)

end Constructions

end BinaryAction

section BiEquivariantMaps

open BinaryAction

/-- A map `f : X → Y` between binary `G`-spaces is **$G$-bi-equivariant** if
`f (bact g x x') = bact g (f x) (f x')` for all `g : G` and `x, x' : X`. -/
@[expose]
def IsBiEquivariant (G : Type*) [Monoid G] {X Y : Type*} [BinaryAction G X] [BinaryAction G Y]
    (f : X → Y) : Prop :=
  ∀ (g : G) (x x' : X), f (bact g x x') = bact g (f x) (f x')

/-- Definitional characterization of `IsBiEquivariant`. -/
theorem isBiEquivariant_def (G : Type*) [Monoid G] {X Y : Type*}
    [BinaryAction G X] [BinaryAction G Y] (f : X → Y) :
    IsBiEquivariant G f = ∀ (g : G) (x x' : X), f (bact g x x') = bact g (f x) (f x') :=
  rfl

/-- Characterization of `IsBiEquivariant` as a universal equivariance identity. -/
theorem isBiEquivariant_iff (G : Type*) [Monoid G] {X Y : Type*}
    [BinaryAction G X] [BinaryAction G Y] (f : X → Y) :
    IsBiEquivariant G f ↔ ∀ (g : G) (x x' : X), f (bact g x x') = bact g (f x) (f x') :=
  Iff.rfl

/-- The identity map is bi-equivariant. -/
theorem isBiEquivariant_id (G : Type*) [Monoid G] (X : Type*) [BinaryAction G X] :
    IsBiEquivariant G (id : X → X) :=
  fun _ _ _ ↦ rfl

/-- Composition of bi-equivariant maps is bi-equivariant. -/
theorem IsBiEquivariant.comp {G : Type*} [Monoid G] {X Y Z : Type*} [BinaryAction G X]
    [BinaryAction G Y] [BinaryAction G Z] {g : Y → Z} {f : X → Y}
    (hg : IsBiEquivariant G g) (hf : IsBiEquivariant G f) :
    IsBiEquivariant G (g ∘ f) :=
  fun k x x' ↦ by simp only [Function.comp_apply, hf k x x', hg k (f x) (f x')]

/-- A continuous bi-equivariant map between binary `G`-spaces. -/
structure BinaryActionHom (G : Type*) [Monoid G] (X Y : Type*) [TopologicalSpace X]
    [TopologicalSpace Y] [BinaryAction G X] [BinaryAction G Y] extends ContinuousMap X Y where
  /-- A bi-equivariant map commutes with the binary action on both spatial arguments. -/
  map_bact' : ∀ (g : G) (x x' : X), toFun (bact g x x') = bact g (toFun x) (toFun x')

namespace BinaryActionHom

section Instances

variable {G : Type*} [Monoid G] {X Y : Type*}
  [TopologicalSpace X] [TopologicalSpace Y] [BinaryAction G X] [BinaryAction G Y]

/-- Function-like coercion for continuous bi-equivariant maps. -/
instance : FunLike (BinaryActionHom G X Y) X Y where
  coe f := f.toContinuousMap
  coe_injective f g h := by
    cases f
    cases g
    congr
    exact DFunLike.coe_injective h

@[ext]
theorem ext {f g : BinaryActionHom G X Y} (h : ∀ x : X, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Continuity class instance for `BinaryActionHom`. -/
@[expose] instance : ContinuousMapClass (BinaryActionHom G X Y) X Y where
  map_continuous f := f.continuous_toFun

@[simp]
theorem toContinuousMap_apply (f : BinaryActionHom G X Y) (x : X) :
    f.toContinuousMap x = f x :=
  rfl

@[simp]
theorem map_bact (f : BinaryActionHom G X Y) (g : G) (x x' : X) :
    f (bact g x x') = bact g (f x) (f x') :=
  f.map_bact' g x x'

/-- Characterization of `IsBiEquivariant` for the underlying function of a `BinaryActionHom`. -/
theorem isBiEquivariant (f : BinaryActionHom G X Y) : IsBiEquivariant G f :=
  f.map_bact'

end Instances

section Combinators

/-- The identity bi-equivariant continuous map. -/
@[expose] def id (G X : Type*) [Monoid G] [TopologicalSpace X] [BinaryAction G X] :
    BinaryActionHom G X X where
  toContinuousMap := ContinuousMap.id X
  map_bact' _ _ _ := rfl

@[simp]
theorem id_apply (G : Type*) [Monoid G] {X : Type*} [TopologicalSpace X] [BinaryAction G X]
    (x : X) :
    id G X x = x :=
  rfl

@[simp]
theorem toContinuousMap_id (G X : Type*) [Monoid G] [TopologicalSpace X] [BinaryAction G X] :
    (id G X).toContinuousMap = ContinuousMap.id X :=
  rfl

/-- Composition of continuous bi-equivariant maps. -/
@[expose] def comp {G : Type*} [Monoid G] {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [BinaryAction G X] [BinaryAction G Y] [BinaryAction G Z]
    (g : BinaryActionHom G Y Z) (f : BinaryActionHom G X Y) : BinaryActionHom G X Z where
  toContinuousMap := g.toContinuousMap.comp f.toContinuousMap
  map_bact' k x x' := by simp

@[simp]
theorem comp_apply {G : Type*} [Monoid G] {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [BinaryAction G X] [BinaryAction G Y] [BinaryAction G Z]
    (g : BinaryActionHom G Y Z) (f : BinaryActionHom G X Y) (x : X) :
    g.comp f x = g (f x) :=
  rfl

@[simp]
theorem toContinuousMap_comp {G : Type*} [Monoid G] {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [BinaryAction G X] [BinaryAction G Y] [BinaryAction G Z]
    (g : BinaryActionHom G Y Z) (f : BinaryActionHom G X Y) :
    (g.comp f).toContinuousMap = g.toContinuousMap.comp f.toContinuousMap :=
  rfl

@[simp]
theorem comp_id {G : Type*} [Monoid G] {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [BinaryAction G X] [BinaryAction G Y] (f : BinaryActionHom G X Y) :
    f.comp (id G X) = f := by
  ext x
  rfl

@[simp]
theorem id_comp {G : Type*} [Monoid G] {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [BinaryAction G X] [BinaryAction G Y] (f : BinaryActionHom G X Y) :
    (id G Y).comp f = f := by
  ext x
  rfl

/-- Associativity of composition for continuous bi-equivariant maps. -/
theorem comp_assoc {G : Type*} [Monoid G] {X Y Z W : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]
    [BinaryAction G X] [BinaryAction G Y] [BinaryAction G Z] [BinaryAction G W]
    (h : BinaryActionHom G Z W) (g : BinaryActionHom G Y Z) (f : BinaryActionHom G X Y) :
    (h.comp g).comp f = h.comp (g.comp f) :=
  rfl

/-- First projection from a product binary `G`-space. -/
@[expose] def fst (G X Y : Type*) [Monoid G] [TopologicalSpace X] [TopologicalSpace Y]
    [BinaryAction G X] [BinaryAction G Y] : BinaryActionHom G (X × Y) X where
  toContinuousMap := ContinuousMap.fst
  map_bact' _ _ _ := rfl

@[simp]
theorem fst_apply (G : Type*) [Monoid G] {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [BinaryAction G X] [BinaryAction G Y] (p : X × Y) :
    fst G X Y p = p.1 :=
  rfl

/-- Second projection from a product binary `G`-space. -/
@[expose] def snd (G X Y : Type*) [Monoid G] [TopologicalSpace X] [TopologicalSpace Y]
    [BinaryAction G X] [BinaryAction G Y] : BinaryActionHom G (X × Y) Y where
  toContinuousMap := ContinuousMap.snd
  map_bact' _ _ _ := rfl

@[simp]
theorem snd_apply (G : Type*) [Monoid G] {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [BinaryAction G X] [BinaryAction G Y] (p : X × Y) :
    snd G X Y p = p.2 :=
  rfl

/-- Product pairing of two continuous bi-equivariant maps with common domain. -/
@[expose] def prodMk {G : Type*} [Monoid G] {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [BinaryAction G X] [BinaryAction G Y] [BinaryAction G Z]
    (f : BinaryActionHom G X Y) (h : BinaryActionHom G X Z) :
    BinaryActionHom G X (Y × Z) where
  toContinuousMap := f.toContinuousMap.prodMk h.toContinuousMap
  map_bact' g x x' := Prod.ext (f.map_bact g x x') (h.map_bact g x x')

@[simp]
theorem prodMk_apply {G : Type*} [Monoid G] {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [BinaryAction G X] [BinaryAction G Y] [BinaryAction G Z]
    (f : BinaryActionHom G X Y) (h : BinaryActionHom G X Z) (x : X) :
    f.prodMk h x = (f x, h x) :=
  rfl

end Combinators

section PullbackAndUnary

/-- Every continuous `G`-equivariant map between unary `G`-spaces is bi-equivariant with respect
to the induced binary actions `BinaryAction.ofMulAction`. -/
@[expose] def ofMulActionHom {G X Y : Type*} [Monoid G] [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction G X] [MulAction G Y] (f : X →[G] Y) (hf : Continuous f) :
    @BinaryActionHom G _ X Y _ _ (ofMulAction G X) (ofMulAction G Y) :=
  let _ := ofMulAction G X
  let _ := ofMulAction G Y
  { toContinuousMap := ⟨f, hf⟩
    map_bact' g _ x' := f.map_smul g x' }

@[simp]
theorem ofMulActionHom_apply {G X Y : Type*} [Monoid G] [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction G X] [MulAction G Y] (f : X →[G] Y) (hf : Continuous f) (x : X) :
    ofMulActionHom f hf x = f x :=
  rfl

/-- Any continuous map is bi-equivariant when domain and codomain carry the trivial binary
action. -/
@[expose]
def trivialMap (G : Type*) [Monoid G] {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) :
    @BinaryActionHom G _ X Y _ _ (trivial G X) (trivial G Y) :=
  let _ := trivial G X
  let _ := trivial G Y
  { toContinuousMap := f
    map_bact' _ _ _ := rfl }

@[simp]
theorem trivialMap_apply (G : Type*) [Monoid G] {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) (x : X) :
    trivialMap G f x = f x :=
  rfl

/-- Pullback of a `G`-bi-equivariant continuous map along a monoid homomorphism `φ : K →* G`. -/
@[expose] def compHom {K G : Type*} [Monoid K] [Monoid G] (φ : K →* G) {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [BinaryAction G X] [BinaryAction G Y]
    (f : BinaryActionHom G X Y) :
    @BinaryActionHom K _ X Y _ _ (BinaryAction.compHom X φ) (BinaryAction.compHom Y φ) :=
  let _ := BinaryAction.compHom X φ
  let _ := BinaryAction.compHom Y φ
  { toContinuousMap := f.toContinuousMap
    map_bact' k x x' := f.map_bact (φ k) x x' }

@[simp]
theorem compHom_apply {K G : Type*} [Monoid K] [Monoid G] (φ : K →* G) {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [BinaryAction G X] [BinaryAction G Y]
    (f : BinaryActionHom G X Y) (x : X) :
    @compHom K G _ _ φ X Y _ _ _ _ f x = f x :=
  rfl

/-- Restriction of a `G`-bi-equivariant continuous map to a subgroup `H ≤ G`. -/
@[expose] def restrictSubgroup {G : Type*} [Group G] (H : Subgroup G) {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [BinaryAction G X] [BinaryAction G Y]
    (f : BinaryActionHom G X Y) :
    @BinaryActionHom H _ X Y _ _
      (BinaryAction.restrictSubgroup H X) (BinaryAction.restrictSubgroup H Y) :=
  compHom H.subtype f

@[simp]
theorem restrictSubgroup_apply {G : Type*} [Group G] (H : Subgroup G) {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [BinaryAction G X] [BinaryAction G Y]
    (f : BinaryActionHom G X Y) (x : X) :
    @restrictSubgroup G _ H X Y _ _ _ _ f x = f x :=
  rfl

end PullbackAndUnary

end BinaryActionHom

end BiEquivariantMaps

section SaturationAndSubspaces

open BinaryAction

/-- The **binary saturation** `G(A, A) = {bact g a a' | g : G, a ∈ A, a' ∈ A}` of a subset
`A ⊆ X`. -/
@[expose] def binarySaturation (G : Type*) [Monoid G] {X : Type*} [BinaryAction G X] (A : Set X) :
    Set X :=
  {y : X | ∃ (g : G) (a a' : X), a ∈ A ∧ a' ∈ A ∧ y = bact g a a'}

/-- Explicit set-comprehension characterization of `binarySaturation`. -/
theorem binarySaturation_def (G : Type*) [Monoid G] {X : Type*} [BinaryAction G X]
    (A : Set X) :
    binarySaturation G A = {y : X | ∃ (g : G) (a a' : X), a ∈ A ∧ a' ∈ A ∧ y = bact g a a'} :=
  rfl

@[simp]
theorem mem_binarySaturation {G : Type*} [Monoid G] {X : Type*} [BinaryAction G X]
    {A : Set X} {y : X} :
    y ∈ binarySaturation G A ↔ ∃ (g : G) (a a' : X), a ∈ A ∧ a' ∈ A ∧ y = bact g a a' :=
  Iff.rfl

/-- Every subset `A ⊆ X` is contained in its binary saturation `G(A, A)`. -/
theorem subset_binarySaturation (G : Type*) [Monoid G] {X : Type*} [BinaryAction G X]
    (A : Set X) :
    A ⊆ binarySaturation G A := fun a ha ↦ ⟨1, a, a, ha, ha, (one_bact a a).symm⟩

/-- Monotonicity of binary saturation. -/
theorem binarySaturation_mono {G : Type*} [Monoid G] {X : Type*} [BinaryAction G X]
    {A B : Set X} (h : A ⊆ B) :
    binarySaturation G A ⊆ binarySaturation G B := by
  rintro y ⟨g, a, a', ha, ha', rfl⟩
  exact ⟨g, a, a', h ha, h ha', rfl⟩

/-- A subset `A ⊆ X` is **$G$-bi-invariant** if `bact g a a' ∈ A` for all `g : G` and
`a, a' ∈ A`. -/
@[expose]
def IsBiInvariant (G : Type*) [Monoid G] {X : Type*} [BinaryAction G X] (A : Set X) : Prop :=
  ∀ (g : G) {a a' : X}, a ∈ A → a' ∈ A → bact g a a' ∈ A

/-- Definitional characterization of `IsBiInvariant`. -/
theorem isBiInvariant_def (G : Type*) [Monoid G] {X : Type*} [BinaryAction G X] (A : Set X) :
    IsBiInvariant G A = ∀ (g : G) {a a' : X}, a ∈ A → a' ∈ A → bact g a a' ∈ A :=
  rfl

/-- Characterization of `IsBiInvariant` as closure under `bact`. -/
theorem isBiInvariant_iff (G : Type*) [Monoid G] {X : Type*} [BinaryAction G X] (A : Set X) :
    IsBiInvariant G A ↔ ∀ (g : G) {a a' : X}, a ∈ A → a' ∈ A → bact g a a' ∈ A :=
  Iff.rfl

/-- A subset `A ⊆ X` is `G`-bi-invariant if and only if it equals its binary saturation
`G(A, A)`. -/
theorem isBiInvariant_iff_binarySaturation_eq (G : Type*) [Monoid G] {X : Type*}
    [BinaryAction G X] (A : Set X) :
    IsBiInvariant G A ↔ binarySaturation G A = A := by
  constructor
  · intro hA
    exact Subset.antisymm (by rintro _ ⟨g, a, a', ha, ha', rfl⟩; exact hA g ha ha')
      (subset_binarySaturation G A)
  · intro hA g a a' ha ha'
    rw [← hA]
    exact ⟨g, a, a', ha, ha', rfl⟩

/-- A **binary $G$-subspace** of a binary $G$-space `X`: a $G$-bi-invariant subset `carrier ⊆ X`. -/
@[ext]
structure BinarySubspace (G : Type*) [Monoid G] (X : Type*) [BinaryAction G X] where
  /-- The underlying subset of `X`. -/
  carrier : Set X
  /-- Closure of `carrier` under the binary action `bact`. -/
  bact_mem' : ∀ (g : G) {a a' : X}, a ∈ carrier → a' ∈ carrier → bact g a a' ∈ carrier

namespace BinarySubspace

section Algebraic

variable {G : Type*} [Monoid G] {X : Type*} [BinaryAction G X]

/-- Membership coercion viewing a `BinarySubspace G X` as a subset of `X`. -/
instance : SetLike (BinarySubspace G X) X where
  coe S := S.carrier
  coe_injective S T h := by cases S; cases T; congr

@[simp]
theorem mem_carrier {S : BinarySubspace G X} {x : X} : x ∈ S.carrier ↔ x ∈ S :=
  Iff.rfl

/-- Bi-invariance of the carrier of a `BinarySubspace`. -/
theorem isBiInvariant (S : BinarySubspace G X) : IsBiInvariant G (S : Set X) :=
  S.bact_mem'

/-- Closure of a `BinarySubspace` under `BinaryAction.bact`. -/
theorem bact_mem (S : BinarySubspace G X) (g : G) {a a' : X} (ha : a ∈ S) (ha' : a' ∈ S) :
    bact g a a' ∈ S :=
  S.bact_mem' g ha ha'

/-- Induced binary action on a `BinarySubspace`. -/
instance instBinaryAction (S : BinarySubspace G X) : BinaryAction G S where
  bact g a a' := ⟨bact g a.1 a'.1, S.bact_mem g a.2 a'.2⟩
  one_bact' a a' := Subtype.ext (one_bact a.1 a'.1)
  mul_bact' g h a a' := Subtype.ext (mul_bact g h a.1 a'.1)

@[simp]
theorem coe_bact (S : BinarySubspace G X) (g : G) (a a' : S) :
    ((bact g a a' : S) : X) = bact g (a : X) (a' : X) :=
  rfl

/-- A `BinarySubspace` of a distributive binary `G`-space is distributive. -/
instance instIsDistributiveBinaryAction [IsDistributiveBinaryAction G X] (S : BinarySubspace G X) :
    IsDistributiveBinaryAction G S where
  bact_dist g h a a' a'' := Subtype.ext (bact_dist g h a.1 a'.1 a''.1)

end Algebraic

section SubspaceMaps

variable {G : Type*} [Monoid G] {X : Type*} [TopologicalSpace X] [BinaryAction G X]

/-- The subtype inclusion `S → X` as a continuous bi-equivariant map. -/
@[expose] def subtype (S : BinarySubspace G X) : BinaryActionHom G S X where
  toContinuousMap := ⟨Subtype.val, continuous_subtype_val⟩
  map_bact' _ _ _ := rfl

@[simp]
theorem subtype_apply (S : BinarySubspace G X) (a : S) : S.subtype a = a :=
  rfl

/-- Corestriction of a continuous bi-equivariant map into a binary `G`-subspace. -/
@[expose] def codRestrict {Y : Type*} [TopologicalSpace Y] [BinaryAction G Y]
    (f : BinaryActionHom G Y X) (S : BinarySubspace G X) (h : ∀ y, f y ∈ S) :
    BinaryActionHom G Y S where
  toContinuousMap := ⟨fun y ↦ ⟨f y, h y⟩, f.continuous.subtype_mk h⟩
  map_bact' g y y' := Subtype.ext (f.map_bact g y y')

@[simp]
theorem coe_codRestrict_apply {Y : Type*} [TopologicalSpace Y] [BinaryAction G Y]
    (f : BinaryActionHom G Y X) (S : BinarySubspace G X) (h : ∀ y, f y ∈ S) (y : Y) :
    ((codRestrict f S h y : S) : X) = f y :=
  rfl

end SubspaceMaps

section Topological

variable {G : Type*} [Monoid G] {X : Type*} [TopologicalSpace G] [TopologicalSpace X]
  [BinaryAction G X]

/-- Continuity of the induced binary action on any `BinarySubspace` with the subspace topology. -/
instance instContinuousBinaryAction [ContinuousBinaryAction G X] (S : BinarySubspace G X) :
    ContinuousBinaryAction G S where
  continuous_bact :=
    (continuous_bact_of_continuous continuous_fst
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).subtype_mk _

end Topological

end BinarySubspace

end SaturationAndSubspaces

section Category

universe u

open BinaryAction

/-- The category `BinaryTopCat G` (written $\mathrm{Bi}\text{-}G\text{-}\mathrm{Top}$) of
continuous binary `G`-spaces and continuous bi-equivariant maps. -/
structure BinaryTopCat (G : Type*) [Monoid G] [TopologicalSpace G] where
  /-- Construct an object of `BinaryTopCat G` from a type carrying the required instances. -/
  of ::
  /-- The underlying type of the binary `G`-space. -/
  carrier : Type u
  /-- The topology on the underlying type. -/
  [str : TopologicalSpace carrier]
  /-- The binary `G`-action on the underlying type. -/
  [action : BinaryAction G carrier]
  /-- Joint continuity of the binary `G`-action on the underlying type. -/
  [cont : ContinuousBinaryAction G carrier]

attribute [instance] BinaryTopCat.str BinaryTopCat.action BinaryTopCat.cont

namespace BinaryTopCat

section BasicCategory

variable {G : Type*} [Monoid G] [TopologicalSpace G]

/-- Coercion from an object of `BinaryTopCat G` to its underlying type. -/
instance : CoeSort (BinaryTopCat.{u} G) (Type u) :=
  ⟨BinaryTopCat.carrier⟩

@[simp]
theorem coe_of (X : Type u) [TopologicalSpace X] [BinaryAction G X] [ContinuousBinaryAction G X] :
    (of (G := G) X : Type u) = X :=
  rfl

/-- Category structure on `BinaryTopCat G` with continuous bi-equivariant maps as morphisms. -/
instance : Category (BinaryTopCat.{u} G) where
  Hom X Y := BinaryActionHom G X Y
  id X := BinaryActionHom.id G X
  comp f g := g.comp f

/-- Concrete category instance for `BinaryTopCat G` over `Type u`. -/
instance : ConcreteCategory.{u} (BinaryTopCat.{u} G) (fun X Y ↦ BinaryActionHom G X Y) where
  hom f := f
  ofHom f := f

/-- View a `BinaryActionHom` as a morphism in `BinaryTopCat G`. -/
abbrev ofHom {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [BinaryAction G X] [BinaryAction G Y] [ContinuousBinaryAction G X]
    [ContinuousBinaryAction G Y] (f : BinaryActionHom G X Y) :
    of (G := G) X ⟶ of (G := G) Y :=
  f

/-- Extensionality for morphisms in `BinaryTopCat G`. -/
theorem hom_ext {X Y : BinaryTopCat.{u} G} {f g : X ⟶ Y}
    (h : ∀ x : X, (f : BinaryActionHom G X Y) x = (g : BinaryActionHom G X Y) x) :
    f = g :=
  BinaryActionHom.ext h

@[simp]
theorem hom_id (X : BinaryTopCat.{u} G) :
    (𝟙 X : X ⟶ X) = BinaryActionHom.id G X :=
  rfl

@[simp]
theorem hom_comp {X Y Z : BinaryTopCat.{u} G} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g : X ⟶ Z) = BinaryActionHom.comp g f :=
  rfl

/-- Evaluation of the identity morphism in `BinaryTopCat G`. -/
theorem id_apply (X : BinaryTopCat.{u} G) (x : X) : (𝟙 X : X ⟶ X) x = x :=
  rfl

/-- Evaluation of composition in `BinaryTopCat G`. -/
theorem comp_apply {X Y Z : BinaryTopCat.{u} G} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g : X ⟶ Z) x = g (f x) :=
  rfl

/-- Forgetful functor from `BinaryTopCat G` to `TopCat`. -/
@[expose] def forgetToTopCat : BinaryTopCat.{u} G ⥤ TopCat.{u} where
  obj X := TopCat.of X
  map f := TopCat.ofHom (f : BinaryActionHom G _ _).toContinuousMap
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp]
theorem forgetToTopCat_obj (X : BinaryTopCat.{u} G) :
    forgetToTopCat.obj X = TopCat.of X :=
  rfl

@[simp]
theorem forgetToTopCat_map {X Y : BinaryTopCat.{u} G} (f : X ⟶ Y) :
    forgetToTopCat.map f = TopCat.ofHom (f : BinaryActionHom G X Y).toContinuousMap :=
  rfl

/-- Covariant restriction functor `BinaryTopCat G ⥤ BinaryTopCat K` induced by a continuous
monoid homomorphism `φ : K →* G`. -/
@[expose] def restrictFunctor {K : Type*} [Monoid K] [TopologicalSpace K] (φ : K →* G)
    (hφ : Continuous φ) :
    BinaryTopCat.{u} G ⥤ BinaryTopCat.{u} K where
  obj X :=
    { carrier := X.carrier
      str := X.str
      action := BinaryAction.compHom X.carrier φ
      cont := BinaryAction.continuousBinaryAction_compHom X.carrier φ hφ }
  map f := BinaryActionHom.compHom φ f
  map_id _ := BinaryActionHom.ext fun _ ↦ rfl
  map_comp _ _ := BinaryActionHom.ext fun _ ↦ rfl

@[simp]
theorem restrictFunctor_obj_carrier {K : Type*} [Monoid K] [TopologicalSpace K]
    (φ : K →* G) (hφ : Continuous φ) (X : BinaryTopCat.{u} G) :
    ((restrictFunctor φ hφ).obj X).carrier = X.carrier :=
  rfl

/-- Action on points of a morphism mapped by `BinaryTopCat.restrictFunctor`. -/
theorem restrictFunctor_map_apply {K : Type*} [Monoid K] [TopologicalSpace K]
    (φ : K →* G) (hφ : Continuous φ) {X Y : BinaryTopCat.{u} G} (f : X ⟶ Y) (x : X) :
    ((restrictFunctor φ hφ).map f : X.carrier → Y.carrier) x = f x :=
  rfl

end BasicCategory

section GroupFunctor

/-- Covariant functor `BinaryTopCat G ⥤ BinaryTopCat H` restricting the acting group to a
subgroup `H ≤ G`. -/
@[expose] def restrictSubgroupFunctor {G : Type*} [Group G] [TopologicalSpace G] (H : Subgroup G) :
    BinaryTopCat.{u} G ⥤ BinaryTopCat.{u} H :=
  restrictFunctor H.subtype continuous_subtype_val

@[simp]
theorem restrictSubgroupFunctor_obj_carrier {G : Type*} [Group G] [TopologicalSpace G]
    (H : Subgroup G) (X : BinaryTopCat.{u} G) :
    ((restrictSubgroupFunctor H).obj X).carrier = X.carrier :=
  rfl

/-- Action on points of a morphism mapped by `BinaryTopCat.restrictSubgroupFunctor`. -/
theorem restrictSubgroupFunctor_map_apply {G : Type*} [Group G] [TopologicalSpace G]
    (H : Subgroup G) {X Y : BinaryTopCat.{u} G} (f : X ⟶ Y) (x : X) :
    ((restrictSubgroupFunctor H).map f : X.carrier → Y.carrier) x = f x :=
  rfl

end GroupFunctor

end BinaryTopCat

end Category

end PaperLib
