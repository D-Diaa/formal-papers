module

public import PaperLib.CategoryTheory.Groupoid.InductiveGroupoid

/-!
# Symmetric Inverse Groupoids, Nystedt Global Actions, and Inverse Monoid Correspondences

Builds on `PaperLib.CategoryTheory.Groupoid.InductiveGroupoid` to develop:

1. **Symmetric inverse groupoid `(PartialPerm X)ᵐᵒᵖ`**: domain, range, composability
   (`dom f = ran g`), identity (`partialId A`), unit (`partialId Set.univ`), and product formulas
   for `ofInverseSemigroup (PartialPerm X)ᵐᵒᵖ`, plus `InverseMonoid (ExelMonoid G)` and
   `IsCoveringHom` (`isCoveringHom_iff_map_one`).
2. **Nystedt global groupoid actions**: `GlobalGroupoidAction 𝒢 X` over `PEquiv` with automatic
   inversion (`act_inv`), domain/range identities (`domSet_eq_domSet_dom`, `ranSet_eq_domSet_ran`),
   `GlobalGroupoidAction.equivCoveringHom`, `GlobalGroupoidAction.IsInductive`, and
   `isInductive_iff`.
3. **Four-way correspondence on inverse monoids**:
   `monoidHomPartialPermOpEquivUnitalInductiveHom`, `unitalInductiveHomEquivCoveringInductiveHom`,
   `coveringInductiveHomEquivInductiveGlobalAction`, and `monoidHomEquivInductiveGlobalAction`.
4. **Concrete `[Nontrivial]` witnesses**: `ExelMonoid (Multiplicative ℤ)`, non-ordered groupoid on
   `Multiplicative ℤ`, non-inductive ordered groupoid on `Bool`, non-covering inductive hom,
   inductive `selfGlobalAction`, and monotone unital non-inductive `nonInductiveActionBool`.

## Main declarations
`PartialGroupoid.instInverseMonoidExelMonoid`, `PartialGroupoid.partialPermOp_dom`,
`PartialGroupoid.partialPermOp_ran`, `PartialGroupoid.partialPermOp_comp_iff`,
`PartialGroupoid.partialPermOp_isIdentity_iff`, `PartialGroupoid.IsCoveringHom`,
`PartialGroupoid.isCoveringHom_iff_map_one`, `GlobalGroupoidAction`,
`GlobalGroupoidAction.equivCoveringHom`, `GlobalGroupoidAction.IsInductive`,
`GlobalGroupoidAction.isInductive_iff`, `PartialGroupoid.monoidHomEquivInductiveGlobalAction`.

##;
Nystedt (2018); `arXiv:1905.09389` Section 4.1.
-/

@[expose] public section

namespace CategoryTheory
universe u v
open InverseSemigroup

namespace PartialGroupoid

section SymmetricInverseGroupoid
variable {X : Type v}
/-- Exel's monoid `ExelMonoid G` is an `InverseMonoid`. -/
noncomputable instance instInverseMonoidExelMonoid {G : Type u} [Group G] :
    InverseMonoid (ExelMonoid G) := {}

/-- Domain in `ofInverseSemigroup (PartialPerm X)ᵐᵒᵖ`. -/
@[grind =] theorem partialPermOp_dom (f : (PartialPerm X)ᵐᵒᵖ) :
    (ofInverseSemigroup (PartialPerm X)ᵐᵒᵖ).dom f =
      MulOpposite.op (PartialPerm.partialId f.unop.dom) := by
  rw [ofInverseSemigroup_dom]
  simpa only [MulOpposite.op_unop] using PartialPerm.star_op_mul_self f.unop

/-- Range in `ofInverseSemigroup (PartialPerm X)ᵐᵒᵖ`. -/
@[grind =] theorem partialPermOp_ran (f : (PartialPerm X)ᵐᵒᵖ) :
    (ofInverseSemigroup (PartialPerm X)ᵐᵒᵖ).ran f =
      MulOpposite.op (PartialPerm.partialId f.unop.ran) := by
  rw [ofInverseSemigroup_ran]
  simpa only [MulOpposite.op_unop] using PartialPerm.op_mul_star_self f.unop

/-- Composability in `ofInverseSemigroup (PartialPerm X)ᵐᵒᵖ`: `dom f = ran g`. -/
theorem partialPermOp_comp_iff {f g : (PartialPerm X)ᵐᵒᵖ} :
    (ofInverseSemigroup (PartialPerm X)ᵐᵒᵖ).Comp f g ↔ f.unop.dom = g.unop.ran := by
  rw [comp_iff_dom_eq_ran, partialPermOp_dom, partialPermOp_ran, MulOpposite.op_inj,
    PartialPerm.partialId_inj]

/-- Identities in `ofInverseSemigroup (PartialPerm X)ᵐᵒᵖ` are the partial identities. -/
theorem partialPermOp_isIdentity_iff {f : (PartialPerm X)ᵐᵒᵖ} :
    (ofInverseSemigroup (PartialPerm X)ᵐᵒᵖ).IsIdentity f ↔
      ∃ A : Set X, f = MulOpposite.op (PartialPerm.partialId A) := by
  rw [ofInverseSemigroup_isIdentity_iff, ← mem_idempotents_unop_iff,
    PartialPerm.mem_idempotents_iff_eq_partialId]
  refine ⟨fun h ↦ ⟨f.unop.dom, MulOpposite.unop_injective (by simpa only [MulOpposite.unop_op])⟩,
    ?_⟩
  rintro ⟨A, rfl⟩; simp only [MulOpposite.unop_op, PartialPerm.dom_partialId]

/-- Pointwise identity characterization in `ofInverseSemigroup (PartialPerm X)ᵐᵒᵖ`. -/
theorem partialPermOp_isIdentity_iff_eq {f : (PartialPerm X)ᵐᵒᵖ} :
    (ofInverseSemigroup (PartialPerm X)ᵐᵒᵖ).IsIdentity f ↔
      ∀ x y : X, y ∈ f.unop.toPEquiv x → y = x := by
  rw [ofInverseSemigroup_isIdentity_iff, ← mem_idempotents_unop_iff,
    PartialPerm.mem_idempotents_iff_eq]

/-- Underlying `PEquiv` of a composable product in `ofInverseSemigroup (PartialPerm X)ᵐᵒᵖ`. -/
theorem partialPermOp_mul_toPEquiv {f g : (PartialPerm X)ᵐᵒᵖ}
    (h : (ofInverseSemigroup (PartialPerm X)ᵐᵒᵖ).Comp f g) :
    ((ofInverseSemigroup (PartialPerm X)ᵐᵒᵖ).mul f g h).unop.toPEquiv =
      g.unop.toPEquiv.trans f.unop.toPEquiv := by
  rw [ofInverseSemigroup_mul]; exact PartialPerm.unop_mul_toPEquiv f g

private lemma partialPerm_one_eq_partialId_univ :
    (1 : PartialPerm X) = PartialPerm.partialId Set.univ := by
  refine PartialPerm.ext_mem_iff fun x y ↦ ?_
  rw [Pseudogroup.one_eq_sSup_idempotents,
    PartialPerm.mem_sSup_iff_of_isCompatibleSet isCompatibleSet_idempotents,
    PartialPerm.mem_toPEquiv_partialId_iff]
  exact ⟨fun ⟨e, he, hy⟩ ↦ ⟨trivial, (PartialPerm.mem_idempotents_iff_eq.mp he x y hy).symm⟩,
    fun ⟨_, hxy⟩ ↦ ⟨PartialPerm.partialId Set.univ, PartialPerm.partialId_mem_idempotents _,
      PartialPerm.mem_toPEquiv_partialId_iff.mpr ⟨trivial, hxy⟩⟩⟩

/-- The unit `1 : (PartialPerm X)ᵐᵒᵖ` equals `MulOpposite.op (partialId Set.univ)`. -/
theorem partialPermOp_one_eq :
    (1 : (PartialPerm X)ᵐᵒᵖ) = MulOpposite.op (PartialPerm.partialId Set.univ) :=
  MulOpposite.unop_injective (by rw [MulOpposite.unop_op]; exact partialPerm_one_eq_partialId_univ)

/-- Domain of `(1 : (PartialPerm X)ᵐᵒᵖ).unop` is `Set.univ`. -/
@[grind =] theorem partialPermOp_one_dom : (1 : (PartialPerm X)ᵐᵒᵖ).unop.dom = Set.univ := by
  rw [partialPermOp_one_eq, MulOpposite.unop_op, PartialPerm.dom_partialId]

/-- An identity of `ofInverseSemigroup (PartialPerm X)ᵐᵒᵖ` equals `1` iff its domain is `univ`. -/
theorem partialPermOp_eq_one_iff_dom_univ {e : (PartialPerm X)ᵐᵒᵖ}
    (he : (ofInverseSemigroup (PartialPerm X)ᵐᵒᵖ).IsIdentity e) :
    e = 1 ↔ e.unop.dom = Set.univ := by
  obtain ⟨A, rfl⟩ := partialPermOp_isIdentity_iff.mp he
  rw [partialPermOp_one_eq, MulOpposite.op_inj, PartialPerm.partialId_inj, MulOpposite.unop_op,
    PartialPerm.dom_partialId]

/-- A partial groupoid homomorphism `φ : G → (PartialPerm X)ᵐᵒᵖ` is *covering* if the domains of
the identity images cover `X`. -/
def IsCoveringHom {G : Type u} (𝒢 : PartialGroupoid G) (φ : G → (PartialPerm X)ᵐᵒᵖ) : Prop :=
  𝒢.IsHom (ofInverseSemigroup (PartialPerm X)ᵐᵒᵖ) φ ∧
    ∀ x : X, ∃ e : G, 𝒢.IsIdentity e ∧ x ∈ (φ e).unop.dom

/-- Definitional unfolding of `IsCoveringHom`. -/
lemma isCoveringHom_def {G : Type u} (𝒢 : PartialGroupoid G) (φ : G → (PartialPerm X)ᵐᵒᵖ) :
    𝒢.IsCoveringHom φ = (𝒢.IsHom (ofInverseSemigroup (PartialPerm X)ᵐᵒᵖ) φ ∧
      ∀ x : X, ∃ e : G, 𝒢.IsIdentity e ∧ x ∈ (φ e).unop.dom) := rfl

/-- Simp characterization of `IsCoveringHom`. -/
@[simp, grind =] theorem isCoveringHom_iff {G : Type u} {𝒢 : PartialGroupoid G}
    {φ : G → (PartialPerm X)ᵐᵒᵖ} :
    𝒢.IsCoveringHom φ ↔ 𝒢.IsHom (ofInverseSemigroup (PartialPerm X)ᵐᵒᵖ) φ ∧
      ∀ x : X, ∃ e : G, 𝒢.IsIdentity e ∧ x ∈ (φ e).unop.dom := Iff.rfl

/-- For a monotone homomorphism from an `InverseMonoid S` into `(PartialPerm X)ᵐᵒᵖ`, being
covering is equivalent to preserving the unit `φ 1 = 1`. -/
theorem isCoveringHom_iff_map_one {S : Type u} [InverseMonoid S] {φ : S → (PartialPerm X)ᵐᵒᵖ}
    (hφ : (ofInverseSemigroup S).IsHom (ofInverseSemigroup (PartialPerm X)ᵐᵒᵖ) φ)
    (hmono : ∀ ⦃a b : S⦄, NaturalLE a b → φ a ≤ φ b) :
    (ofInverseSemigroup S).IsCoveringHom φ ↔ φ 1 = 1 := by
  have h1id : (ofInverseSemigroup S).IsIdentity (1 : S) :=
    ofInverseSemigroup_isIdentity_iff.mpr (by rw [mem_idempotents_iff, mul_one])
  rw [isCoveringHom_iff, and_iff_right hφ]
  refine ⟨fun hcov ↦ ?_, fun h1 x ↦ ⟨1, h1id, by rw [h1, partialPermOp_one_dom]; trivial⟩⟩
  rw [partialPermOp_eq_one_iff_dom_univ (hφ.map_isIdentity h1id)]
  refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
  obtain ⟨e, he, hx⟩ := hcov x
  have he_idem : e ∈ idempotents S := ofInverseSemigroup_isIdentity_iff.mp he
  have he_le : NaturalLE e 1 := by
    rw [naturalLE_iff, one_mul, star_eq_self_of_mem_idempotents he_idem,
      mem_idempotents_iff.mp he_idem]
  obtain ⟨y, hy⟩ := PartialPerm.mem_dom_iff.mp hx
  exact PartialPerm.mem_dom_iff.mpr
    ⟨y, PartialPerm.le_iff_mem.mp (MulOpposite.unop_le_unop.mpr (hmono he_le)) x y hy⟩
end SymmetricInverseGroupoid
end PartialGroupoid

/-- A *global groupoid action* of `𝒢` on `X` (Nystedt 2018): partial bijections `act g : X ≃. X`
whose identity domains cover `X`, acting as partial identities on `𝒢.identities`, and satisfying
`β_g ∘ β_h = β_{gh}` on composable pairs. -/
@[ext] structure GlobalGroupoidAction {G : Type u} (𝒢 : PartialGroupoid G) (X : Type v) where
  /-- Partial bijection assigned to each arrow `g : G`. -/
  act : G → (X ≃. X)
  /-- Covering condition: every point lies in the domain of some identity action. -/
  cover : ∀ x : X, ∃ e : G, 𝒢.IsIdentity e ∧ (act e x).isSome
  /-- Identity arrows act as partial identities. -/
  act_id_eq_partialId : ∀ ⦃e : G⦄, 𝒢.IsIdentity e → ∀ x y : X, y ∈ act e x → y = x
  /-- Multiplicativity on composable pairs: `β_g ∘ β_h = β_{gh}`. -/
  act_comp : ∀ ⦃g h : G⦄ (hgh : 𝒢.Comp g h), (act h).trans (act g) = act (𝒢.mul g h hgh)

namespace GlobalGroupoidAction
section Basic
variable {G : Type u} {𝒢 : PartialGroupoid G} {X : Type v}
/-- Constructor deriving `act_id_eq_partialId` automatically from `act_comp`. -/
def ofActComp (act : G → (X ≃. X))
    (cover : ∀ x : X, ∃ e : G, 𝒢.IsIdentity e ∧ (act e x).isSome)
    (act_comp : ∀ ⦃g h : G⦄ (hgh : 𝒢.Comp g h), (act h).trans (act g) = act (𝒢.mul g h hgh)) :
    GlobalGroupoidAction 𝒢 X where
  act := act; cover := cover; act_comp := act_comp
  act_id_eq_partialId {e} he x y hy := by
    have htrans : (act e).trans (act e) = act e := by
      simpa only [𝒢.mul_left_of_isIdentity he] using act_comp (𝒢.comp_of_isIdentity_self he)
    exact PartialPerm.mem_idempotents_iff_eq.mp
      (PartialPerm.ext htrans : (⟨act e⟩ : PartialPerm X) * ⟨act e⟩ = ⟨act e⟩) x y hy

/-- Domain set `dom (act g)` of an arrow action. -/
def domSet (β : GlobalGroupoidAction 𝒢 X) (g : G) : Set X := {x : X | (β.act g x).isSome}

/-- Definitional unfolding of `domSet`. -/
lemma domSet_def (β : GlobalGroupoidAction 𝒢 X) (g : G) :
    β.domSet g = {x : X | (β.act g x).isSome} := rfl

/-- Membership characterization for `domSet`. -/
@[simp, grind =] theorem mem_domSet_iff {β : GlobalGroupoidAction 𝒢 X} {g : G} {x : X} :
    x ∈ β.domSet g ↔ ∃ y : X, y ∈ β.act g x := by
  rw [domSet_def, Set.mem_ofPred_eq, Option.isSome_iff_exists]; rfl

/-- Range set `ran (act g)` of an arrow action. -/
def ranSet (β : GlobalGroupoidAction 𝒢 X) (g : G) : Set X := {y : X | (β.act g).symm y |>.isSome}

/-- Membership characterization for `ranSet`. -/
@[simp, grind =] theorem mem_ranSet_iff {β : GlobalGroupoidAction 𝒢 X} {g : G} {y : X} :
    y ∈ β.ranSet g ↔ ∃ x : X, y ∈ β.act g x := by
  rw [ranSet, Set.mem_ofPred_eq, Option.isSome_iff_exists]
  exact exists_congr fun _ ↦ PEquiv.mem_iff_mem (β.act g)

/-- Associated map `G → (PartialPerm X)ᵐᵒᵖ` sending `g ↦ MulOpposite.op ⟨β.act g⟩`. -/
def toPartialPermOp (β : GlobalGroupoidAction 𝒢 X) (g : G) : (PartialPerm X)ᵐᵒᵖ :=
  MulOpposite.op ⟨β.act g⟩

/-- Definitional unfolding of `toPartialPermOp`. -/
lemma toPartialPermOp_def (β : GlobalGroupoidAction 𝒢 X) (g : G) :
    β.toPartialPermOp g = MulOpposite.op ⟨β.act g⟩ := rfl

/-- Domain of `(β.toPartialPermOp g).unop` equals `β.domSet g`. -/
@[simp, grind =] lemma dom_unop_toPartialPermOp (β : GlobalGroupoidAction 𝒢 X) (g : G) :
    (β.toPartialPermOp g).unop.dom = β.domSet g := rfl

/-- Range of `(β.toPartialPermOp g).unop` equals `β.ranSet g`. -/
@[simp, grind =] lemma ran_unop_toPartialPermOp (β : GlobalGroupoidAction 𝒢 X) (g : G) :
    (β.toPartialPermOp g).unop.ran = β.ranSet g := rfl

private lemma mem_act_inv_of_mem_act (β : GlobalGroupoidAction 𝒢 X) (g : G) {x y : X}
    (hy : y ∈ β.act g x) : x ∈ β.act (𝒢.inv g) y := by
  have hran : (β.act g).trans (β.act (𝒢.ran g)) = β.act g := by
    simpa only [𝒢.mul_ran] using β.act_comp (𝒢.comp_ran g)
  have hgg' : (β.act (𝒢.inv g)).trans (β.act g) = β.act (𝒢.ran g) := by
    simpa only [𝒢.mul_self_inv] using β.act_comp (𝒢.comp_self_inv g)
  obtain ⟨z, hzg, hzy⟩ := (PEquiv.mem_trans _ _ _ _).mp (by rw [hran]; exact hy)
  obtain rfl : z = y := Option.some.inj (hzg.symm.trans hy)
  obtain ⟨x', hx', hy'⟩ := (PEquiv.mem_trans _ _ _ _).mp (by rw [hgg']; exact hzy)
  exact ((β.act g).inj hy' hy) ▸ hx'

/-- Automatic inversion law: `act (g⁻¹) = (act g).symm`. -/
@[simp, grind =] theorem act_inv (β : GlobalGroupoidAction 𝒢 X) (g : G) :
    β.act (𝒢.inv g) = (β.act g).symm := by
  refine PEquiv.ext fun y ↦ Option.ext fun x ↦ ?_
  change x ∈ β.act (𝒢.inv g) y ↔ x ∈ (β.act g).symm y; rw [PEquiv.mem_iff_mem]
  exact ⟨fun hx ↦ by simpa only [𝒢.inv_inv] using β.mem_act_inv_of_mem_act (𝒢.inv g) hx,
    β.mem_act_inv_of_mem_act g⟩

/-- The domain of `act g` equals the domain of `act (d(g))`. -/
theorem domSet_eq_domSet_dom (β : GlobalGroupoidAction 𝒢 X) (g : G) :
    β.domSet g = β.domSet (𝒢.dom g) := by
  ext x; simp only [mem_domSet_iff]; constructor
  · rintro ⟨y, hy⟩
    have hcomp : (β.act (𝒢.dom g)).trans (β.act g) = β.act g := by
      simpa only [𝒢.mul_dom] using β.act_comp (𝒢.comp_dom g)
    obtain ⟨z, hz, _⟩ := (PEquiv.mem_trans _ _ _ _).mp (by rw [hcomp]; exact hy)
    exact ⟨z, hz⟩
  · rintro ⟨z, hz⟩
    have hzx : z = x := β.act_id_eq_partialId (𝒢.isIdentity_dom g) x z hz; subst hzx
    have hcomp : (β.act g).trans (β.act (𝒢.inv g)) = β.act (𝒢.dom g) := by
      simpa only [𝒢.mul_inv_self] using β.act_comp (𝒢.comp_inv_self g)
    obtain ⟨y, hy, _⟩ := (PEquiv.mem_trans _ _ _ _).mp (by rw [hcomp]; exact hz)
    exact ⟨y, hy⟩

/-- The range of `act g` equals the domain of `act (r(g))`. -/
theorem ranSet_eq_domSet_ran (β : GlobalGroupoidAction 𝒢 X) (g : G) :
    β.ranSet g = β.domSet (𝒢.ran g) := by
  have h1 : β.ranSet g = β.domSet (𝒢.inv g) := by
    ext y; simp only [mem_ranSet_iff, mem_domSet_iff, β.act_inv, PEquiv.mem_iff_mem]
  rw [h1, β.domSet_eq_domSet_dom (𝒢.inv g), 𝒢.dom_inv]

/-- Every global groupoid action yields a covering partial groupoid homomorphism. -/
theorem isCoveringHom_toPartialPermOp (β : GlobalGroupoidAction 𝒢 X) :
    𝒢.IsCoveringHom β.toPartialPermOp := by
  refine ⟨PartialGroupoid.isHom_iff.mpr fun g h hgh ↦ ?_, fun x ↦ β.cover x⟩
  have hcomp : (PartialGroupoid.ofInverseSemigroup (PartialPerm X)ᵐᵒᵖ).Comp
      (β.toPartialPermOp g) (β.toPartialPermOp h) := by
    rw [PartialGroupoid.partialPermOp_comp_iff, dom_unop_toPartialPermOp, ran_unop_toPartialPermOp,
      β.domSet_eq_domSet_dom g, β.ranSet_eq_domSet_ran h, 𝒢.comp_iff_dom_eq_ran.mp hgh]
  refine ⟨hcomp, MulOpposite.unop_injective (PartialPerm.ext ?_)⟩
  rw [PartialGroupoid.partialPermOp_mul_toPEquiv hcomp]; exact β.act_comp hgh

/-- **Nystedt's correspondence**: global groupoid actions of `𝒢` on `X` are equivalent to covering
partial groupoid homomorphisms `𝒢 → (PartialPerm X)ᵐᵒᵖ`. -/
def equivCoveringHom (𝒢 : PartialGroupoid G) (X : Type v) :
    GlobalGroupoidAction 𝒢 X ≃ {φ : G → (PartialPerm X)ᵐᵒᵖ // 𝒢.IsCoveringHom φ} where
  toFun β := ⟨β.toPartialPermOp, β.isCoveringHom_toPartialPermOp⟩
  invFun φ :=
    { act := fun g ↦ (φ.1 g).unop.toPEquiv
      cover := fun x ↦ φ.2.2 x
      act_id_eq_partialId := fun {e} he x y hy ↦
        (PartialGroupoid.partialPermOp_isIdentity_iff_eq.mp (φ.2.1.map_isIdentity he)) x y hy
      act_comp := fun {g h} hgh ↦ by
        have hm := φ.2.1.map_mul hgh; rw [PartialGroupoid.ofInverseSemigroup_mul] at hm
        exact congrArg (fun p : (PartialPerm X)ᵐᵒᵖ ↦ p.unop.toPEquiv) hm }
  left_inv _ := GlobalGroupoidAction.ext (funext fun _ ↦ rfl)
  right_inv _ := Subtype.ext (funext fun _ ↦ rfl)

/-- Forward evaluation of `equivCoveringHom`. -/
@[simp, grind =] lemma equivCoveringHom_apply (β : GlobalGroupoidAction 𝒢 X) (g : G) :
    (equivCoveringHom 𝒢 X β).1 g = MulOpposite.op ⟨β.act g⟩ := rfl

/-- Inverse evaluation of `equivCoveringHom`. -/
@[simp, grind =] lemma equivCoveringHom_symm_act
    (φ : {φ : G → (PartialPerm X)ᵐᵒᵖ // 𝒢.IsCoveringHom φ}) (g : G) :
    ((equivCoveringHom 𝒢 X).symm φ).act g = (φ.1 g).unop.toPEquiv := rfl

/-- A global groupoid action is *inductive* if `β.toPartialPermOp` is an inductive homomorphism. -/
def IsInductive [PartialOrder G] (hI : 𝒢.IsInductiveGroupoid)
    (β : GlobalGroupoidAction 𝒢 X) : Prop :=
  𝒢.IsInductiveHom (PartialGroupoid.ofInverseSemigroup (PartialPerm X)ᵐᵒᵖ) hI
    (PartialGroupoid.ofInverseSemigroup_isInductiveGroupoid_of_pseudogroup (PartialPerm X)ᵐᵒᵖ)
    β.toPartialPermOp

/-- Definitional unfolding of `GlobalGroupoidAction.IsInductive`. -/
lemma isInductive_def [PartialOrder G] (hI : 𝒢.IsInductiveGroupoid)
    (β : GlobalGroupoidAction 𝒢 X) :
    β.IsInductive hI = 𝒢.IsInductiveHom (PartialGroupoid.ofInverseSemigroup (PartialPerm X)ᵐᵒᵖ) hI
      (PartialGroupoid.ofInverseSemigroup_isInductiveGroupoid_of_pseudogroup (PartialPerm X)ᵐᵒᵖ)
      β.toPartialPermOp := rfl

/-- Characterization of inductive global actions: monotonicity of `act` plus preservation of binary
identity meets as intersections of identity domains. -/
theorem isInductive_iff [PartialOrder G] (hI : 𝒢.IsInductiveGroupoid)
    (β : GlobalGroupoidAction 𝒢 X) :
    β.IsInductive hI ↔ (∀ ⦃g h : G⦄, g ≤ h → β.act g ≤ β.act h) ∧
      (∀ (e f : G) (he : 𝒢.IsIdentity e) (hf : 𝒢.IsIdentity f),
        β.domSet (hI.idemInf e f he hf) = β.domSet e ∩ β.domSet f) := by
  have hhom := β.isCoveringHom_toPartialPermOp.1
  have hid_eq : ∀ {e : G} (he : 𝒢.IsIdentity e),
      β.toPartialPermOp e = MulOpposite.op (PartialPerm.partialId (β.domSet e)) := fun {e} he ↦ by
    obtain ⟨A, hA⟩ := PartialGroupoid.partialPermOp_isIdentity_iff.mp (hhom.map_isIdentity he)
    have hdom : A = β.domSet e := by
      simpa only [dom_unop_toPartialPermOp, MulOpposite.unop_op, PartialPerm.dom_partialId] using
        (congrArg (fun p : (PartialPerm X)ᵐᵒᵖ ↦ p.unop.dom) hA).symm
    exact hA.trans (by rw [hdom])
  have hinf_eq : ∀ {e f : G} (he : 𝒢.IsIdentity e) (hf : 𝒢.IsIdentity f),
      (PartialGroupoid.ofInverseSemigroup_isInductiveGroupoid_of_pseudogroup
          (PartialPerm X)ᵐᵒᵖ).idemInf (β.toPartialPermOp e) (β.toPartialPermOp f)
        (hhom.map_isIdentity he) (hhom.map_isIdentity hf) =
      MulOpposite.op (PartialPerm.partialId (β.domSet e ∩ β.domSet f)) := fun he hf ↦ by
    rw [PartialGroupoid.ofInverseSemigroup_idemInf_eq
        (fun a b ↦ (Pseudogroup.le_iff_eq_mul_star_self a b).trans naturalLE_iff.symm),
      hid_eq he, hid_eq hf, ← MulOpposite.op_mul, PartialPerm.partialId_mul_partialId,
      Set.inter_comm]
  rw [isInductive_def, PartialGroupoid.isInductiveHom_iff, PartialGroupoid.isOrderedHom_iff,
    and_iff_right hhom]
  refine and_congr ⟨fun h _ _ hgh ↦ MulOpposite.unop_le_unop.mpr (h hgh),
    fun h _ _ hgh ↦ MulOpposite.unop_le_unop.mp (h hgh)⟩
    ⟨fun h e f he hf ↦ ?_, fun h _ e f he hf ↦ ?_⟩
  · have h1 := (h hhom e f he hf).trans (hinf_eq he hf)
    rwa [hid_eq (hI.idemInf_isIdentity e f he hf), MulOpposite.op_inj,
      PartialPerm.partialId_inj] at h1
  · rw [hid_eq (hI.idemInf_isIdentity e f he hf), hinf_eq he hf, h e f he hf]
end Basic
end GlobalGroupoidAction

/-! ### 5b. Four-Way Equivalence on Inverse Monoids -/

namespace PartialGroupoid
section FourWayEquivalence
variable {S : Type u} [InverseMonoid S] {X : Type v}
/-- Unital monoid homomorphisms `S →* (PartialPerm X)ᵐᵒᵖ` (with canonical `MulOpposite.monoid`)
are equivalent to unital inductive groupoid homomorphisms. -/
noncomputable def monoidHomPartialPermOpEquivUnitalInductiveHom [PartialOrder S]
    (hS : ∀ a b : S, a ≤ b ↔ NaturalLE a b) :
    (S →* (PartialPerm X)ᵐᵒᵖ) ≃
      {φ : S → (PartialPerm X)ᵐᵒᵖ //
        (ofInverseSemigroup S).IsInductiveHom (ofInverseSemigroup (PartialPerm X)ᵐᵒᵖ)
          (ofInverseSemigroup_isInductiveGroupoid_of_le_iff hS)
          (ofInverseSemigroup_isInductiveGroupoid_of_pseudogroup (PartialPerm X)ᵐᵒᵖ) φ ∧
          φ 1 = 1} where
  toFun f := ⟨f, (isMulHom_iff_isInductiveHom hS
      (fun a b ↦ (Pseudogroup.le_iff_eq_mul_star_self a b).trans naturalLE_iff.symm)).mp
      (map_mul f), map_one f⟩
  invFun φ := ⟨⟨φ.1, φ.2.2⟩, (isMulHom_iff_isInductiveHom hS
      (fun a b ↦ (Pseudogroup.le_iff_eq_mul_star_self a b).trans naturalLE_iff.symm)).mpr φ.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Unital inductive homomorphisms into `(PartialPerm X)ᵐᵒᵖ` are equivalent to covering inductive
homomorphisms on any `InverseMonoid S`. -/
noncomputable def unitalInductiveHomEquivCoveringInductiveHom [PartialOrder S]
    (hS : ∀ a b : S, a ≤ b ↔ NaturalLE a b) :
    {φ : S → (PartialPerm X)ᵐᵒᵖ //
      (ofInverseSemigroup S).IsInductiveHom (ofInverseSemigroup (PartialPerm X)ᵐᵒᵖ)
        (ofInverseSemigroup_isInductiveGroupoid_of_le_iff hS)
        (ofInverseSemigroup_isInductiveGroupoid_of_pseudogroup (PartialPerm X)ᵐᵒᵖ) φ ∧ φ 1 = 1} ≃
    {φ : S → (PartialPerm X)ᵐᵒᵖ //
      (ofInverseSemigroup S).IsInductiveHom (ofInverseSemigroup (PartialPerm X)ᵐᵒᵖ)
        (ofInverseSemigroup_isInductiveGroupoid_of_le_iff hS)
        (ofInverseSemigroup_isInductiveGroupoid_of_pseudogroup (PartialPerm X)ᵐᵒᵖ) φ ∧
        (ofInverseSemigroup S).IsCoveringHom φ} where
  toFun φ := ⟨φ.1, φ.2.1,
    (isCoveringHom_iff_map_one φ.2.1.toIsHom (fun _ _ h ↦ φ.2.1.monotone ((hS _ _).mpr h))).mpr
      φ.2.2⟩
  invFun φ := ⟨φ.1, φ.2.1,
    (isCoveringHom_iff_map_one φ.2.1.toIsHom (fun _ _ h ↦ φ.2.1.monotone ((hS _ _).mpr h))).mp
      φ.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Covering inductive homomorphisms into `(PartialPerm X)ᵐᵒᵖ` are equivalent to inductive global
groupoid actions of `ofInverseSemigroup S` on `X`. -/
noncomputable def coveringInductiveHomEquivInductiveGlobalAction [PartialOrder S]
    (hS : ∀ a b : S, a ≤ b ↔ NaturalLE a b) :
    {φ : S → (PartialPerm X)ᵐᵒᵖ //
      (ofInverseSemigroup S).IsInductiveHom (ofInverseSemigroup (PartialPerm X)ᵐᵒᵖ)
        (ofInverseSemigroup_isInductiveGroupoid_of_le_iff hS)
        (ofInverseSemigroup_isInductiveGroupoid_of_pseudogroup (PartialPerm X)ᵐᵒᵖ) φ ∧
        (ofInverseSemigroup S).IsCoveringHom φ} ≃
    {β : GlobalGroupoidAction (ofInverseSemigroup S) X //
      β.IsInductive (ofInverseSemigroup_isInductiveGroupoid_of_le_iff hS)} where
  toFun φ := ⟨(GlobalGroupoidAction.equivCoveringHom (ofInverseSemigroup S) X).symm
      ⟨φ.1, φ.2.2⟩, φ.2.1⟩
  invFun β := ⟨β.1.toPartialPermOp, β.2, β.1.isCoveringHom_toPartialPermOp⟩
  left_inv _ := rfl
  right_inv _ := Subtype.ext (GlobalGroupoidAction.ext (funext fun _ ↦ rfl))

/-- **Four-way equivalence on inverse monoids**: `S →* (PartialPerm X)ᵐᵒᵖ` is equivalent to
inductive global groupoid actions of `ofInverseSemigroup S` on `X`. -/
noncomputable def monoidHomEquivInductiveGlobalActionOfLe [PartialOrder S]
    (hS : ∀ a b : S, a ≤ b ↔ NaturalLE a b) :
    (S →* (PartialPerm X)ᵐᵒᵖ) ≃
      {β : GlobalGroupoidAction (ofInverseSemigroup S) X //
        β.IsInductive (ofInverseSemigroup_isInductiveGroupoid_of_le_iff hS)} :=
  (monoidHomPartialPermOpEquivUnitalInductiveHom hS).trans
    ((unitalInductiveHomEquivCoveringInductiveHom hS).trans
      (coveringInductiveHomEquivInductiveGlobalAction hS))
end FourWayEquivalence

/-- Four-way equivalence on any `InverseMonoid S` equipped with `naturalPartialOrder S`. -/
noncomputable def monoidHomEquivInductiveGlobalAction (S : Type u) [InverseMonoid S] (X : Type v) :
    (S →* (PartialPerm X)ᵐᵒᵖ) ≃
      {β : GlobalGroupoidAction (ofInverseSemigroup S) X //
        @GlobalGroupoidAction.IsInductive S (ofInverseSemigroup S) X (naturalPartialOrder S)
          (ofInverseSemigroup_isInductiveGroupoid S) β} :=
  @monoidHomEquivInductiveGlobalActionOfLe S _ X (naturalPartialOrder S) (fun _ _ ↦ Iff.rfl)

/-- Forward evaluation of `monoidHomEquivInductiveGlobalAction`. -/
@[simp, grind =] lemma monoidHomEquivInductiveGlobalAction_apply {S : Type u} [InverseMonoid S]
    {X : Type v} (f : S →* (PartialPerm X)ᵐᵒᵖ) (s : S) :
    (monoidHomEquivInductiveGlobalAction S X f).1.act s = (f s).unop.toPEquiv := rfl

/-- Inverse evaluation of `monoidHomEquivInductiveGlobalAction`. -/
@[simp, grind =] lemma monoidHomEquivInductiveGlobalAction_symm_apply {S : Type u}
    [InverseMonoid S] {X : Type v}
    (β : {β : GlobalGroupoidAction (ofInverseSemigroup S) X //
      @GlobalGroupoidAction.IsInductive S (ofInverseSemigroup S) X (naturalPartialOrder S)
        (ofInverseSemigroup_isInductiveGroupoid S) β}) (s : S) :
    (monoidHomEquivInductiveGlobalAction S X).symm β s = MulOpposite.op ⟨β.1.act s⟩ := rfl

/-! ### 6. Concrete `[Nontrivial]` Witnesses and Sharpness Counterexamples -/

section Witnesses
/-- Positive `[Nontrivial]` witness: `ExelMonoid (Multiplicative ℤ)` is inductive. -/
theorem exelMonoid_int_isInductiveGroupoid :
    @IsInductiveGroupoid (ExelMonoid (Multiplicative ℤ))
      (ofInverseSemigroup (ExelMonoid (Multiplicative ℤ)))
      (naturalPartialOrder (ExelMonoid (Multiplicative ℤ))) :=
  ofInverseSemigroup_isInductiveGroupoid (ExelMonoid (Multiplicative ℤ))

/-- Negative `[Nontrivial]` witness for `IsOrderedGroupoid`: `ofGroup (Multiplicative ℤ)` with the
standard order on `ℤ` violates `(OG1)`. -/
theorem not_isOrderedGroupoid_multiplicative_int_stdOrder :
    let inst : PartialOrder (Multiplicative ℤ) := PartialOrder.lift Multiplicative.toAdd
      (fun _ _ h ↦ Multiplicative.toAdd.injective h)
    ¬ @IsOrderedGroupoid (Multiplicative ℤ) (ofGroup (Multiplicative ℤ)) inst := by
  intro inst hOG
  have hle : (1 : Multiplicative ℤ) ≤ Multiplicative.ofAdd (1 : ℤ) := by
    change (0 : ℤ) ≤ 1; omega
  have hinv := @IsOrderedGroupoid.inv_mono _ _ inst hOG _ _ hle
  rw [ofGroup_inv, ofGroup_inv] at hinv
  change (0 : ℤ) ≤ (-1 : ℤ) at hinv; omega

/-- Discrete partial groupoid on `Bool` (`mul? a b = some a` iff `a = b`). -/
def discreteBoolGroupoid : PartialGroupoid Bool where
  mul? a b := if a = b then some a else none
  mul?_assoc a b c := by cases a <;> cases b <;> cases c <;> decide
  comp_assoc_iff a b c := by cases a <;> cases b <;> cases c <;> decide
  exists_left_right_id a := by
    refine ⟨⟨a, ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩, by simp⟩,
      ⟨a, ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩, by simp⟩⟩ <;> (cases a <;> cases b <;> simp_all)
  exists_inv a := ⟨a, ⟨a, ⟨fun b hb ↦ by cases a <;> cases b <;> simp_all,
      fun b hb ↦ by cases a <;> cases b <;> simp_all⟩, by simp⟩,
    ⟨a, ⟨fun b hb ↦ by cases a <;> cases b <;> simp_all,
      fun b hb ↦ by cases a <;> cases b <;> simp_all⟩, by simp⟩⟩

/-- Separation witness on `[Nontrivial]` `Bool`: under equality order, `discreteBoolGroupoid` is
ordered yet not inductive (`false` and `true` have no common lower bound). -/
theorem discreteBoolGroupoid_isOrdered_not_isInductive :
    let inst : PartialOrder Bool :=
      { le := Eq, lt := fun _ _ ↦ False, le_refl := Eq.refl,
        le_trans := fun _ _ _ ↦ Eq.trans,
        lt_iff_le_not_ge := fun _ _ ↦ ⟨False.elim, fun ⟨h1, h2⟩ ↦ h2 h1.symm⟩,
        le_antisymm := fun _ _ h _ ↦ h }
    @IsOrderedGroupoid Bool discreteBoolGroupoid inst ∧
      ¬ @IsInductiveGroupoid Bool discreteBoolGroupoid inst := by
  intro inst
  have hdom : ∀ a : Bool, discreteBoolGroupoid.dom a = a := fun a ↦ by
    have h := discreteBoolGroupoid.mul?_dom a
    change (if a = discreteBoolGroupoid.dom a then some a else none) = some a at h
    cases ha : a <;> cases hd : discreteBoolGroupoid.dom a <;> simp_all
  refine ⟨⟨fun _ _ h ↦ h ▸ rfl, fun _ _ _ _ _ _ hxu hyv ↦ by subst hxu; subst hyv; rfl,
    fun x e _ hle ↦ ⟨x, ⟨rfl, (hdom x).trans (hle.trans (hdom x)).symm⟩, fun _ ⟨hyx, _⟩ ↦ hyx⟩⟩,
    fun hI ↦ ?_⟩
  obtain ⟨m, _, hmf, hmt, _⟩ := hI.2 false true
    (discreteBoolGroupoid.isIdentity_iff_eq_dom.mpr (hdom false).symm)
    (discreteBoolGroupoid.isIdentity_iff_eq_dom.mpr (hdom true).symm)
  exact Bool.noConfusion (hmf.symm.trans hmt)

/-- Negative witness for `IsCoveringHom`: on any nonempty `X`, the constant empty map
`g ↦ MulOpposite.op ⟨⊥⟩` is an inductive groupoid homomorphism yet not covering. -/
theorem constBot_isInductiveHom_not_isCoveringHom {G : Type u} (𝒢 : PartialGroupoid G)
    [PartialOrder G] (hI : 𝒢.IsInductiveGroupoid) {X : Type v} [Nonempty X] :
    𝒢.IsInductiveHom (ofInverseSemigroup (PartialPerm X)ᵐᵒᵖ) hI
      (ofInverseSemigroup_isInductiveGroupoid_of_pseudogroup (PartialPerm X)ᵐᵒᵖ)
      (fun _ ↦ MulOpposite.op ⟨⊥⟩) ∧
      ¬ 𝒢.IsCoveringHom (fun _ : G ↦ (MulOpposite.op ⟨⊥⟩ : (PartialPerm X)ᵐᵒᵖ)) := by
  have hbot_dom : (⟨⊥⟩ : PartialPerm X).dom = ∅ := Set.ext fun _ ↦ by
    simp only [PartialPerm.mem_dom_iff, PEquiv.bot_apply, Option.not_mem_none, exists_false,
      Set.mem_empty_iff_false]
  have hbot_ran : (⟨⊥⟩ : PartialPerm X).ran = ∅ := Set.ext fun _ ↦ by
    simp only [PartialPerm.mem_ran_iff, PEquiv.bot_apply, Option.not_mem_none, exists_false,
      Set.mem_empty_iff_false]
  have hbot_comp : (ofInverseSemigroup (PartialPerm X)ᵐᵒᵖ).Comp
      (MulOpposite.op ⟨⊥⟩) (MulOpposite.op ⟨⊥⟩) := by
    rw [partialPermOp_comp_iff, MulOpposite.unop_op, hbot_dom, hbot_ran]
  have hbot_mul : (MulOpposite.op (⟨⊥⟩ : PartialPerm X)) * MulOpposite.op ⟨⊥⟩ =
      MulOpposite.op ⟨⊥⟩ := MulOpposite.unop_injective <| PartialPerm.ext_mem_iff fun _ _ ↦ by
    simp only [PartialPerm.mem_unop_mul_iff, MulOpposite.unop_op, PEquiv.bot_apply,
      Option.not_mem_none, and_self, exists_false]
  have hhom : 𝒢.IsHom (ofInverseSemigroup (PartialPerm X)ᵐᵒᵖ) (fun _ ↦ MulOpposite.op ⟨⊥⟩) :=
    isHom_iff.mpr fun _ _ _ ↦ ⟨hbot_comp, by rw [ofInverseSemigroup_mul, hbot_mul]⟩
  refine ⟨⟨⟨hhom, fun _ _ _ ↦ le_rfl⟩, fun _ _ _ _ _ ↦ ?_⟩, fun hcov ↦ ?_⟩
  · rw [ofInverseSemigroup_idemInf_eq
      (fun a b ↦ (Pseudogroup.le_iff_eq_mul_star_self a b).trans naturalLE_iff.symm), hbot_mul]
  · obtain ⟨x⟩ := ‹Nonempty X›; obtain ⟨_, _, hx⟩ := hcov.2 x
    rw [MulOpposite.unop_op, hbot_dom] at hx; exact hx

/-- Canonical inductive global action of `ofInverseSemigroup (PartialPerm X)ᵐᵒᵖ` on `X`. -/
noncomputable def selfGlobalAction (X : Type v) :
    GlobalGroupoidAction (ofInverseSemigroup (PartialPerm X)ᵐᵒᵖ) X :=
  GlobalGroupoidAction.ofActComp (fun f ↦ f.unop.toPEquiv)
    (fun x ↦ ⟨1, ofInverseSemigroup_isIdentity_iff.mpr (by rw [mem_idempotents_iff, mul_one]),
      by change x ∈ (1 : (PartialPerm X)ᵐᵒᵖ).unop.dom; rw [partialPermOp_one_dom]; trivial⟩)
    (fun {_ _} hfg ↦ (partialPermOp_mul_toPEquiv hfg).symm)

/-- `selfGlobalAction X` is an inductive global groupoid action for every `X`. -/
theorem selfGlobalAction_isInductive (X : Type v) :
    (selfGlobalAction X).IsInductive
      (ofInverseSemigroup_isInductiveGroupoid_of_pseudogroup (PartialPerm X)ᵐᵒᵖ) :=
  isInductiveHom_id (ofInverseSemigroup (PartialPerm X)ᵐᵒᵖ)
    (ofInverseSemigroup_isInductiveGroupoid_of_pseudogroup (PartialPerm X)ᵐᵒᵖ)

/-- Auxiliary partial action on `Bool` mapping `⊥` to `⊥` and every nonempty bijection to `id`. -/
noncomputable def nonInductiveAct (f : (PartialPerm Bool)ᵐᵒᵖ) : Bool ≃. Bool := by
  classical exact if f = MulOpposite.op ⟨⊥⟩ then ⊥ else PEquiv.refl Bool

private lemma nonInductiveAct_of_eq {f : (PartialPerm Bool)ᵐᵒᵖ}
    (hf : f = MulOpposite.op ⟨⊥⟩) : nonInductiveAct f = ⊥ := by
  classical simp [nonInductiveAct, hf]

private lemma nonInductiveAct_of_ne {f : (PartialPerm Bool)ᵐᵒᵖ}
    (hf : f ≠ MulOpposite.op ⟨⊥⟩) : nonInductiveAct f = PEquiv.refl Bool := by
  classical simp [nonInductiveAct, hf]

/-- Sharpness witness on `[Nontrivial]` `Bool`: sending `⊥ ↦ ⊥` and every nonempty bijection to
`PEquiv.refl Bool` is a covering, monotone, unital `GlobalGroupoidAction` failing `IsInductive`. -/
noncomputable def nonInductiveActionBool :
    GlobalGroupoidAction (ofInverseSemigroup (PartialPerm Bool)ᵐᵒᵖ) Bool :=
  GlobalGroupoidAction.ofActComp nonInductiveAct
    (fun x ↦ by
      have h1ne : (1 : (PartialPerm Bool)ᵐᵒᵖ) ≠ MulOpposite.op ⟨⊥⟩ := fun h ↦ by
        have hd := congrArg (fun p : (PartialPerm Bool)ᵐᵒᵖ ↦ p.unop.dom) h
        rw [partialPermOp_one_dom, MulOpposite.unop_op] at hd
        obtain ⟨_, hy⟩ := PartialPerm.mem_dom_iff.mp (hd ▸ Set.mem_univ true)
        simp only [PEquiv.bot_apply, Option.not_mem_none] at hy
      refine ⟨1, ofInverseSemigroup_isIdentity_iff.mpr (by rw [mem_idempotents_iff, mul_one]), ?_⟩
      rw [nonInductiveAct_of_ne h1ne, PEquiv.refl_apply]; rfl)
    (fun {f g} hfg ↦ by
      have hbot_iff : ∀ h : (PartialPerm Bool)ᵐᵒᵖ, h = MulOpposite.op ⟨⊥⟩ ↔ h.unop.dom = ∅ :=
        fun h ↦ ⟨fun heq ↦ by
          rw [heq, MulOpposite.unop_op]; ext x
          simp only [PartialPerm.mem_dom_iff, PEquiv.bot_apply, Option.not_mem_none, exists_false,
            Set.mem_empty_iff_false],
          fun hd ↦ MulOpposite.unop_injective <| PartialPerm.ext_mem_iff fun x y ↦ by
            simp only [MulOpposite.unop_op, PEquiv.bot_apply, Option.not_mem_none, iff_false]
            exact fun hy ↦ by
              have hx := PartialPerm.mem_dom_iff.mpr ⟨y, hy⟩; rw [hd] at hx; exact hx⟩
      have hran_iff : ∀ h : (PartialPerm Bool)ᵐᵒᵖ, h.unop.dom = ∅ ↔ h.unop.ran = ∅ := fun h ↦ by
        simp only [Set.eq_empty_iff_forall_notMem, PartialPerm.mem_dom_iff, PartialPerm.mem_ran_iff,
          not_exists]; exact ⟨fun hd y x hy ↦ hd x y hy, fun hr x y hy ↦ hr y x hy⟩
      have hdom_mul : ((ofInverseSemigroup (PartialPerm Bool)ᵐᵒᵖ).mul f g hfg).unop.dom =
          g.unop.dom := by
        simpa only [partialPermOp_dom, MulOpposite.unop_op, PartialPerm.dom_partialId] using
          congrArg (fun p : (PartialPerm Bool)ᵐᵒᵖ ↦ p.unop.dom)
            ((ofInverseSemigroup (PartialPerm Bool)ᵐᵒᵖ).dom_mul hfg)
      have hfg_eq : (f = MulOpposite.op ⟨⊥⟩) ↔ (g = MulOpposite.op ⟨⊥⟩) := by
        rw [hbot_iff f, hbot_iff g, partialPermOp_comp_iff.mp hfg, hran_iff g]
      have hmul_eq : ((ofInverseSemigroup (PartialPerm Bool)ᵐᵒᵖ).mul f g hfg =
          MulOpposite.op ⟨⊥⟩) ↔ (g = MulOpposite.op ⟨⊥⟩) := by
        rw [hbot_iff, hbot_iff g, hdom_mul]
      by_cases hg : g = MulOpposite.op ⟨⊥⟩
      · rw [nonInductiveAct_of_eq hg, nonInductiveAct_of_eq (hfg_eq.mpr hg),
          nonInductiveAct_of_eq (hmul_eq.mpr hg), PEquiv.bot_trans]
      · rw [nonInductiveAct_of_ne hg, nonInductiveAct_of_ne (fun h ↦ hg (hfg_eq.mp h)),
          nonInductiveAct_of_ne (fun h ↦ hg (hmul_eq.mp h)), PEquiv.refl_trans])

/-- `nonInductiveActionBool` is monotone (`IsOrderedHom`) yet NOT `IsInductive`: it fails to
preserve the binary meet `partialId {false} ∧ partialId {true} = ⊥`. -/
theorem nonInductiveActionBool_monotone_and_not_isInductive :
    (∀ ⦃f g : (PartialPerm Bool)ᵐᵒᵖ⦄, f ≤ g →
      nonInductiveActionBool.act f ≤ nonInductiveActionBool.act g) ∧
    ¬ nonInductiveActionBool.IsInductive
      (ofInverseSemigroup_isInductiveGroupoid_of_pseudogroup (PartialPerm Bool)ᵐᵒᵖ) := by
  refine ⟨fun f g hfg ↦ ?_, fun hI ↦ ?_⟩
  · change nonInductiveAct f ≤ nonInductiveAct g
    by_cases hf : f = MulOpposite.op ⟨⊥⟩
    · rw [nonInductiveAct_of_eq hf]; exact bot_le
    · have hg : g ≠ MulOpposite.op ⟨⊥⟩ := fun h ↦ hf <| le_antisymm (h ▸ hfg) <|
        MulOpposite.unop_le_unop.mp (PartialPerm.le_iff_mem.mpr fun _ _ hy ↦
          False.elim (Option.not_mem_none _ hy))
      rw [nonInductiveAct_of_ne hf, nonInductiveAct_of_ne hg]
  · have hdom := ((GlobalGroupoidAction.isInductive_iff _ _).mp hI).2
    let e : (PartialPerm Bool)ᵐᵒᵖ := MulOpposite.op (PartialPerm.partialId {false})
    let f : (PartialPerm Bool)ᵐᵒᵖ := MulOpposite.op (PartialPerm.partialId {true})
    have he : (ofInverseSemigroup (PartialPerm Bool)ᵐᵒᵖ).IsIdentity e :=
      partialPermOp_isIdentity_iff.mpr ⟨{false}, rfl⟩
    have hf : (ofInverseSemigroup (PartialPerm Bool)ᵐᵒᵖ).IsIdentity f :=
      partialPermOp_isIdentity_iff.mpr ⟨{true}, rfl⟩
    have hinf_eq : (ofInverseSemigroup_isInductiveGroupoid_of_pseudogroup
        (PartialPerm Bool)ᵐᵒᵖ).idemInf e f he hf = MulOpposite.op ⟨⊥⟩ := by
      rw [ofInverseSemigroup_idemInf_eq
        (fun a b ↦ (Pseudogroup.le_iff_eq_mul_star_self a b).trans naturalLE_iff.symm)]
      refine MulOpposite.unop_injective (PartialPerm.ext_mem_iff fun _ _ ↦ ?_)
      simp only [e, f, ← MulOpposite.op_mul, PartialPerm.partialId_mul_partialId,
        MulOpposite.unop_op, PartialPerm.mem_toPEquiv_partialId_iff, Set.mem_inter_iff,
        Set.mem_singleton_iff, PEquiv.bot_apply, Option.not_mem_none, iff_false]
      rintro ⟨⟨h1, h2⟩, _⟩; exact Bool.noConfusion (h1.symm.trans h2)
    have hne : ∀ b : Bool, MulOpposite.op (PartialPerm.partialId {b}) ≠
        (MulOpposite.op ⟨⊥⟩ : (PartialPerm Bool)ᵐᵒᵖ) := fun b h ↦ by
      have hm : b ∈ (PartialPerm.partialId ({b} : Set Bool)).toPEquiv b :=
        PartialPerm.mem_toPEquiv_partialId_iff.mpr ⟨rfl, rfl⟩
      have h1 := congrArg (fun p : (PartialPerm Bool)ᵐᵒᵖ ↦ p.unop.toPEquiv b) h
      simp only [MulOpposite.unop_op, PEquiv.bot_apply] at h1
      rw [h1] at hm; exact Option.not_mem_none _ hm
    have hmem : false ∈ nonInductiveActionBool.domSet e ∩ nonInductiveActionBool.domSet f := by
      refine ⟨GlobalGroupoidAction.mem_domSet_iff.mpr ⟨false, ?_⟩,
        GlobalGroupoidAction.mem_domSet_iff.mpr ⟨false, ?_⟩⟩
      · change false ∈ nonInductiveAct e false
        rw [nonInductiveAct_of_ne (hne false), PEquiv.refl_apply]; rfl
      · change false ∈ nonInductiveAct f false
        rw [nonInductiveAct_of_ne (hne true), PEquiv.refl_apply]; rfl
    rw [← hdom e f he hf, hinf_eq, GlobalGroupoidAction.mem_domSet_iff] at hmem
    obtain ⟨y, hy⟩ := hmem
    change y ∈ nonInductiveAct (MulOpposite.op ⟨⊥⟩) false at hy
    rw [nonInductiveAct_of_eq rfl, PEquiv.bot_apply] at hy
    exact Option.not_mem_none _ hy
end Witnesses
end PartialGroupoid
end CategoryTheory
