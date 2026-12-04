module

public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.Group.Opposite
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.Group.Units.Hom
public import Mathlib.GroupTheory.OreLocalization.Basic

import Mathlib.Tactic.Group

/-!
# Right Ore Monoids and Localization Groups of Fractions

This module develops the right Ore condition on monoids (`Monoid.HasRightOreProperty`),
left-cancellative right Ore monoids (`Monoid.IsRightOreMonoid`), their equivalence with left
`OreLocalization.OreSet` structures on the top submonoid of the multiplicative opposite
$M^{\mathrm{op}}$, the right Ore equivalence relation (`OreGroup.rel`) and its characterization
via elementary right-scaling steps (`OreGroup.stepRel`), the Ore localization group (`OreGroup`),
its universal mapping property (`OreGroup.lift`), and its canonical multiplicative isomorphism with
$\bigl((M^{\mathrm{op}})[(M^{\mathrm{op}})^{-1}]\bigr)^{\mathrm{op}}$
(`OreGroup.mulEquivOreLocalization`).

## Main declarations

- `Monoid.HasRightOreProperty`, `Monoid.IsRightOreMonoid`,
  `Monoid.IsRightOreMonoid.oreSetTopMulOpposite`,
  `Monoid.isRightOreMonoid_iff_nonempty_oreSetTopMulOpposite`: right Ore common-multiple property,
  left-cancellative right Ore monoids, and the equivalence with a left `OreLocalization.OreSet`
  structure on $\top \le M^{\mathrm{op}}$.
- `OreGroup.stepRel`, `OreGroup.relFun`, `OreGroup.rel`, `OreGroup.rel_iff_eqvGen_stepRel`:
  elementary right-scaling steps and the right Ore equivalence relation on $M \times M$.
- `OreGroup`, `OreGroup.mk`, `OreGroup.comp`, `OreGroup.instGroup`: the Ore localization group of
  right fractions $M \times M / {\sim}$ and its group structure.
- `OreGroup.of`, `OreGroup.injective_of_iff`, `OreGroup.liftHom`, `OreGroup.lift`,
  `OreGroup.mulEquivOreLocalization`: canonical homomorphism $\iota : M \to^* \mathrm{OreGroup}(M)$,
  its right-cancellativity injectivity criterion, the universal bijection on group homomorphisms,
  and the canonical group isomorphism with
  $\bigl((M^{\mathrm{op}})[(M^{\mathrm{op}})^{-1}]\bigr)^{\mathrm{op}}$.
-/

@[expose] public section

namespace Monoid

section RightOreDefs

variable (M : Type*) [Monoid M]

/-- A monoid $M$ satisfies the right Ore property if any two elements $x, y \in M$ admit a common
right multiple $x u = y v$ with $u, v \in M$. -/
def HasRightOreProperty : Prop :=
  ∀ x y : M, ∃ u v : M, x * u = y * v

/-- Definitional unfolding of `Monoid.HasRightOreProperty`. -/
lemma hasRightOreProperty_def :
    HasRightOreProperty M = ∀ x y : M, ∃ u v : M, x * u = y * v :=
  rfl

/-- Characterization of `Monoid.HasRightOreProperty` via common right multiples. -/
@[grind =]
lemma hasRightOreProperty_iff :
    HasRightOreProperty M ↔ ∀ x y : M, ∃ u v : M, x * u = y * v :=
  Iff.rfl

/-- A monoid $M$ is a right Ore monoid if it is left-cancellative and satisfies the right Ore
property. -/
def IsRightOreMonoid : Prop :=
  IsLeftCancelMul M ∧ HasRightOreProperty M

/-- Definitional unfolding of `Monoid.IsRightOreMonoid`. -/
lemma isRightOreMonoid_def :
    IsRightOreMonoid M = (IsLeftCancelMul M ∧ HasRightOreProperty M) :=
  rfl

/-- Characterization of `Monoid.IsRightOreMonoid` as left-cancellativity plus
`Monoid.HasRightOreProperty`. -/
@[grind =]
lemma isRightOreMonoid_iff :
    IsRightOreMonoid M ↔ IsLeftCancelMul M ∧ HasRightOreProperty M :=
  Iff.rfl

end RightOreDefs

section RightOreProperties

variable {M : Type*} [Monoid M]

/-- Left-cancellativity projection from `Monoid.IsRightOreMonoid`. -/
lemma IsRightOreMonoid.isLeftCancelMul (h : IsRightOreMonoid M) : IsLeftCancelMul M :=
  h.1

/-- Right Ore property projection from `Monoid.IsRightOreMonoid`. -/
lemma IsRightOreMonoid.hasRightOreProperty (h : IsRightOreMonoid M) : HasRightOreProperty M :=
  h.2

/-- Every commutative monoid satisfies `Monoid.HasRightOreProperty`. -/
lemma hasRightOreProperty_of_commMonoid {N : Type*} [CommMonoid N] : HasRightOreProperty N :=
  fun x y ↦ ⟨y, x, mul_comm x y⟩

/-- Every left-cancellative commutative monoid is a right Ore monoid. -/
lemma isRightOreMonoid_of_commMonoid {N : Type*} [CommMonoid N] [IsLeftCancelMul N] :
    IsRightOreMonoid N :=
  ⟨inferInstance, hasRightOreProperty_of_commMonoid⟩

/-- Every right Ore monoid $M$ induces a Mathlib left `OreLocalization.OreSet` structure on the top
submonoid of the multiplicative opposite $M^{\mathrm{op}}$. -/
@[instance_reducible]
noncomputable def IsRightOreMonoid.oreSetTopMulOpposite (h : IsRightOreMonoid M) :
    OreLocalization.OreSet (⊤ : Submonoid Mᵐᵒᵖ) where
  ore_right_cancel r₁ r₂ s hrs := by
    have : IsLeftCancelMul M := h.1
    have h_unop : s.1.unop * r₁.unop = s.1.unop * r₂.unop := congrArg MulOpposite.unop hrs
    have heq : r₁ = r₂ := MulOpposite.unop_injective (mul_left_cancel h_unop)
    exact ⟨1, by rw [heq]⟩
  oreNum r s := MulOpposite.op (h.2 r.unop s.1.unop).choose_spec.choose
  oreDenom r s := ⟨MulOpposite.op (h.2 r.unop s.1.unop).choose, trivial⟩
  ore_eq r s := MulOpposite.unop_injective (h.2 r.unop s.1.unop).choose_spec.choose_spec

/-- Any left `OreLocalization.OreSet` structure on $\top \le M^{\mathrm{op}}$ implies
`Monoid.HasRightOreProperty` on $M$. -/
theorem hasRightOreProperty_of_oreSetTopMulOpposite
    [OreLocalization.OreSet (⊤ : Submonoid Mᵐᵒᵖ)] : HasRightOreProperty M := by
  intro x y
  let sy : (⊤ : Submonoid Mᵐᵒᵖ) := ⟨MulOpposite.op y, Submonoid.mem_top _⟩
  refine ⟨(OreLocalization.oreDenom (MulOpposite.op x) sy).1.unop,
    (OreLocalization.oreNum (MulOpposite.op x) sy).unop, ?_⟩
  exact congrArg MulOpposite.unop (OreLocalization.ore_eq (MulOpposite.op x) sy)

/-- A left-cancellative monoid $M$ satisfies `Monoid.IsRightOreMonoid` if and only if
$\top \le M^{\mathrm{op}}$ admits a left `OreLocalization.OreSet` structure. -/
theorem isRightOreMonoid_iff_nonempty_oreSetTopMulOpposite [IsLeftCancelMul M] :
    IsRightOreMonoid M ↔ Nonempty (OreLocalization.OreSet (⊤ : Submonoid Mᵐᵒᵖ)) :=
  ⟨fun h ↦ ⟨h.oreSetTopMulOpposite⟩,
    fun ⟨_⟩ ↦ ⟨inferInstance, hasRightOreProperty_of_oreSetTopMulOpposite⟩⟩

end RightOreProperties

section RightOreWitnesses

/-- $\mathrm{Multiplicative}\,\mathbb{N}$ is a right Ore monoid. -/
lemma isRightOreMonoid_multiplicative_nat : IsRightOreMonoid (Multiplicative ℕ) :=
  isRightOreMonoid_of_commMonoid

/-- Positive non-vacuity witness for `Monoid.HasRightOreProperty` on
$\mathrm{Multiplicative}\,\mathbb{N}$. -/
lemma exists_hasRightOreProperty :
    ∃ (N : Type) (_ : Monoid N) (_ : Nontrivial N), HasRightOreProperty N :=
  ⟨Multiplicative ℕ, inferInstance, inferInstance, hasRightOreProperty_of_commMonoid⟩

/-- Positive non-vacuity witness for `Monoid.IsRightOreMonoid` on
$\mathrm{Multiplicative}\,\mathbb{N}$. -/
lemma exists_isRightOreMonoid :
    ∃ (N : Type) (_ : Monoid N) (_ : Nontrivial N), IsRightOreMonoid N :=
  ⟨Multiplicative ℕ, inferInstance, inferInstance, isRightOreMonoid_multiplicative_nat⟩

/-- The free monoid `FreeMonoid Bool` on two generators is cancellative and nontrivial, yet fails
`Monoid.HasRightOreProperty` because words starting with `true` and `false` have no common right
multiple. -/
lemma not_hasRightOreProperty_freeMonoid_bool : ¬ HasRightOreProperty (FreeMonoid Bool) := by
  intro h
  obtain ⟨u, v, huv⟩ := h (FreeMonoid.of true) (FreeMonoid.of false)
  have hlist : (FreeMonoid.of true * u).toList = (FreeMonoid.of false * v).toList :=
    congrArg FreeMonoid.toList huv
  simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
    List.cons.injEq] at hlist
  exact Bool.noConfusion hlist.1

/-- The free monoid `FreeMonoid Bool` on two generators does not satisfy
`Monoid.IsRightOreMonoid`. -/
lemma not_isRightOreMonoid_freeMonoid_bool : ¬ IsRightOreMonoid (FreeMonoid Bool) :=
  fun h ↦ not_hasRightOreProperty_freeMonoid_bool h.2

/-- Negative non-tautology witness for `Monoid.HasRightOreProperty` on `FreeMonoid Bool`. -/
lemma exists_not_hasRightOreProperty :
    ∃ (N : Type) (_ : CancelMonoid N) (_ : Nontrivial N), ¬ HasRightOreProperty N :=
  ⟨FreeMonoid Bool, inferInstance,
    ⟨⟨FreeMonoid.of true, FreeMonoid.of false, fun h ↦ by
      have := congrArg FreeMonoid.toList h
      simp at this⟩⟩,
    not_hasRightOreProperty_freeMonoid_bool⟩

/-- Negative non-tautology witness for `Monoid.IsRightOreMonoid` on `FreeMonoid Bool`. -/
lemma exists_not_isRightOreMonoid :
    ∃ (N : Type) (_ : CancelMonoid N) (_ : Nontrivial N), ¬ IsRightOreMonoid N :=
  ⟨FreeMonoid Bool, inferInstance,
    ⟨⟨FreeMonoid.of true, FreeMonoid.of false, fun h ↦ by
      have := congrArg FreeMonoid.toList h
      simp at this⟩⟩,
    not_isRightOreMonoid_freeMonoid_bool⟩

end RightOreWitnesses

end Monoid

namespace OreGroup

section Relations

variable (M : Type*) [Monoid M]

/-- The elementary right-scaling relation on $M \times M$ given by $(x, y) \sim_0 (x z, y z)$ for
$z \in M$. -/
def stepRel (p q : M × M) : Prop :=
  ∃ z : M, q = (p.1 * z, p.2 * z)

/-- Definitional unfolding of `OreGroup.stepRel`. -/
lemma stepRel_def (p q : M × M) :
    stepRel M p q = ∃ z : M, q = (p.1 * z, p.2 * z) :=
  rfl

/-- Characterization of `OreGroup.stepRel`: $p, q \in M \times M$ satisfy `stepRel` iff
$q = (p_1 z, p_2 z)$ for some $z \in M$. -/
@[grind =]
lemma stepRel_iff {p q : M × M} :
    stepRel M p q ↔ ∃ z : M, q = (p.1 * z, p.2 * z) :=
  Iff.rfl

/-- The underlying binary relation of right Ore equivalence on $M \times M$: two pairs $(x, y)$
and $(x', y')$ are related iff there exist $u, v \in M$ with $x u = x' v$ and $y u = y' v$. -/
def relFun (p q : M × M) : Prop :=
  ∃ u v : M, p.1 * u = q.1 * v ∧ p.2 * u = q.2 * v

/-- Definitional unfolding of `OreGroup.relFun`. -/
lemma relFun_def (p q : M × M) :
    relFun M p q = ∃ u v : M, p.1 * u = q.1 * v ∧ p.2 * u = q.2 * v :=
  rfl

/-- Characterization of `OreGroup.relFun` via common right multiples on $M \times M$. -/
@[grind =]
lemma relFun_iff {p q : M × M} :
    relFun M p q ↔ ∃ u v : M, p.1 * u = q.1 * v ∧ p.2 * u = q.2 * v :=
  Iff.rfl

variable {M}

private lemma relFun_of_stepRel {p q : M × M} (h : stepRel M p q) : relFun M p q := by
  rcases h with ⟨z, rfl⟩
  exact ⟨z, 1, by simp, by simp⟩

private lemma relFun_refl (p : M × M) : relFun M p p :=
  ⟨1, 1, rfl, rfl⟩

private lemma relFun_symm {p q : M × M} (h : relFun M p q) : relFun M q p := by
  rcases h with ⟨u, v, h1, h2⟩
  exact ⟨v, u, h1.symm, h2.symm⟩

private lemma relFun_trans (hOre : Monoid.HasRightOreProperty M)
    {p q r : M × M} (hpq : relFun M p q) (hqr : relFun M q r) :
    relFun M p r := by
  rcases hpq with ⟨u, v, hpq1, hpq2⟩
  rcases hqr with ⟨u', v', hqr1, hqr2⟩
  obtain ⟨w₁, w₂, hw⟩ := hOre v u'
  refine ⟨u * w₁, v' * w₂, ?_, ?_⟩
  · calc
      p.1 * (u * w₁) = (p.1 * u) * w₁ := (mul_assoc _ _ _).symm
      _ = (q.1 * v) * w₁ := by rw [hpq1]
      _ = q.1 * (v * w₁) := mul_assoc _ _ _
      _ = q.1 * (u' * w₂) := by rw [hw]
      _ = (q.1 * u') * w₂ := (mul_assoc _ _ _).symm
      _ = (r.1 * v') * w₂ := by rw [hqr1]
      _ = r.1 * (v' * w₂) := mul_assoc _ _ _
  · calc
      p.2 * (u * w₁) = (p.2 * u) * w₁ := (mul_assoc _ _ _).symm
      _ = (q.2 * v) * w₁ := by rw [hpq2]
      _ = q.2 * (v * w₁) := mul_assoc _ _ _
      _ = q.2 * (u' * w₂) := by rw [hw]
      _ = (q.2 * u') * w₂ := (mul_assoc _ _ _).symm
      _ = (r.2 * v') * w₂ := by rw [hqr2]
      _ = r.2 * (v' * w₂) := mul_assoc _ _ _

variable (M) in
/-- The right Ore equivalence relation on $M \times M$ for a monoid $M$ satisfying
`Monoid.HasRightOreProperty`. -/
def rel (hOre : Monoid.HasRightOreProperty M) : Setoid (M × M) where
  r := relFun M
  iseqv := by exact ⟨relFun_refl, relFun_symm, relFun_trans hOre⟩

/-- Characterization of `(OreGroup.rel M hOre).r` via common right multiples. -/
@[grind =]
lemma rel_iff (hOre : Monoid.HasRightOreProperty M) {p q : M × M} :
    (rel M hOre).r p q ↔ ∃ u v : M, p.1 * u = q.1 * v ∧ p.2 * u = q.2 * v :=
  Iff.rfl

/-- The right Ore equivalence relation `OreGroup.rel` coincides with the equivalence relation
generated by the elementary right-scaling steps $(x, y) \sim_0 (x z, y z)$. -/
theorem rel_iff_eqvGen_stepRel (hOre : Monoid.HasRightOreProperty M) {p q : M × M} :
    (rel M hOre).r p q ↔ Relation.EqvGen (stepRel M) p q := by
  constructor
  · rintro ⟨u, v, h1, h2⟩
    have hp : Relation.EqvGen (stepRel M) p (p.1 * u, p.2 * u) :=
      Relation.EqvGen.rel p (p.1 * u, p.2 * u) ⟨u, rfl⟩
    have hq : Relation.EqvGen (stepRel M) q (p.1 * u, p.2 * u) :=
      Relation.EqvGen.rel q (p.1 * u, p.2 * u) ⟨v, Prod.ext h1 h2⟩
    exact Relation.EqvGen.trans _ _ _ hp (Relation.EqvGen.symm _ _ hq)
  · intro h
    induction h with
    | rel _ _ hab => exact relFun_of_stepRel hab
    | refl a => exact relFun_refl a
    | symm _ _ _ ih => exact relFun_symm ih
    | trans _ _ _ _ _ ih1 ih2 => exact relFun_trans hOre ih1 ih2

private lemma eq_of_rel_of_mul_right (hOre : Monoid.HasRightOreProperty M)
    {α : Type*} (F : M × M → α) (hF : ∀ x y z : M, F (x * z, y * z) = F (x, y))
    {p q : M × M} (hpq : (rel M hOre).r p q) :
    F p = F q := by
  rcases hpq with ⟨u, v, h1, h2⟩
  calc
    F p = F (p.1 * u, p.2 * u) := (hF p.1 p.2 u).symm
    _ = F (q.1 * v, q.2 * v) := by rw [h1, h2]
    _ = F q := hF q.1 q.2 v

end Relations

section RelationWitnesses

/-- Positive non-vacuity witness for `OreGroup.stepRel` on distinct pairs over
$\mathrm{Multiplicative}\,\mathbb{N}$. -/
lemma exists_stepRel :
    ∃ p q : Multiplicative ℕ × Multiplicative ℕ, p ≠ q ∧ stepRel (Multiplicative ℕ) p q := by
  refine ⟨(1, 1), (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1), fun h ↦ ?_,
    ⟨Multiplicative.ofAdd 1, by simp⟩⟩
  have h1 : (0 : ℕ) = 1 :=
    congrArg (fun x : Multiplicative ℕ × Multiplicative ℕ ↦ Multiplicative.toAdd x.1) h
  omega

/-- Negative non-tautology witness for `OreGroup.relFun` on distinct pairs over
$\mathrm{Multiplicative}\,\mathbb{N}$. -/
lemma exists_not_relFun :
    ∃ p q : Multiplicative ℕ × Multiplicative ℕ, p ≠ q ∧ ¬ relFun (Multiplicative ℕ) p q := by
  refine ⟨(1, 1), (Multiplicative.ofAdd 1, 1), fun h ↦ ?_, ?_⟩
  · have h1 : (0 : ℕ) = 1 :=
      congrArg (fun x : Multiplicative ℕ × Multiplicative ℕ ↦ Multiplicative.toAdd x.1) h
    omega
  · rintro ⟨u, v, h1, h2⟩
    simp only [one_mul] at h1 h2
    rw [h2] at h1
    have h3 : Multiplicative.toAdd v = 1 + Multiplicative.toAdd v :=
      congrArg Multiplicative.toAdd h1
    omega

/-- Positive non-vacuity witness for `OreGroup.relFun` on distinct pairs over
$\mathrm{Multiplicative}\,\mathbb{N}$. -/
lemma exists_relFun :
    ∃ p q : Multiplicative ℕ × Multiplicative ℕ, p ≠ q ∧ relFun (Multiplicative ℕ) p q := by
  obtain ⟨p, q, hpq, hstep⟩ := exists_stepRel
  exact ⟨p, q, hpq, relFun_of_stepRel hstep⟩

/-- Negative non-tautology witness for `OreGroup.stepRel` on distinct pairs over
$\mathrm{Multiplicative}\,\mathbb{N}$. -/
lemma exists_not_stepRel :
    ∃ p q : Multiplicative ℕ × Multiplicative ℕ, p ≠ q ∧ ¬ stepRel (Multiplicative ℕ) p q := by
  obtain ⟨p, q, hpq, hnot⟩ := exists_not_relFun
  exact ⟨p, q, hpq, fun h ↦ hnot (relFun_of_stepRel h)⟩

end RelationWitnesses

end OreGroup

/-- The Ore localization group of right fractions of a monoid $M$ satisfying
`Monoid.HasRightOreProperty`, constructed as the quotient of $M \times M$ by `OreGroup.rel`. -/
def OreGroup (M : Type*) [Monoid M] (hOre : Monoid.HasRightOreProperty M) : Type _ :=
  Quotient (OreGroup.rel M hOre)

namespace OreGroup

section QuotientBasics

variable {M : Type*} [Monoid M] (hOre : Monoid.HasRightOreProperty M)

/-- The equivalence class $[x, y] \in \mathrm{OreGroup}(M)$ of a pair $(x, y) \in M \times M$. -/
def mk (x y : M) : OreGroup M hOre :=
  Quotient.mk (rel M hOre) (x, y)

/-- Definitional unfolding of `OreGroup.mk`. -/
lemma mk_def (x y : M) :
    mk hOre x y = Quotient.mk (rel M hOre) (x, y) :=
  rfl

/-- Quotient induction principle for `OreGroup`. -/
@[elab_as_elim]
lemma ind_mk {motive : OreGroup M hOre → Prop} (hmk : ∀ x y : M, motive (mk hOre x y))
    (g : OreGroup M hOre) : motive g :=
  Quotient.ind (fun p ↦ hmk p.1 p.2) g

/-- Binary quotient induction principle for `OreGroup`. -/
@[elab_as_elim]
lemma ind₂_mk {motive : OreGroup M hOre → OreGroup M hOre → Prop}
    (hmk : ∀ x₁ y₁ x₂ y₂ : M, motive (mk hOre x₁ y₁) (mk hOre x₂ y₂))
    (g₁ g₂ : OreGroup M hOre) : motive g₁ g₂ :=
  Quotient.ind₂ (fun p q ↦ hmk p.1 p.2 q.1 q.2) g₁ g₂

/-- Equality of right fraction classes in `OreGroup` via common right multiples. -/
lemma mk_eq_mk_iff {x y x' y' : M} :
    mk hOre x y = mk hOre x' y' ↔ ∃ u v : M, x * u = x' * v ∧ y * u = y' * v :=
  Quotient.eq

/-- Canceling a common right factor `z` in a right Ore fraction `mk hOre (x * z) (y * z)`. -/
@[simp, grind =]
lemma mk_mul_right (x y z : M) :
    mk hOre (x * z) (y * z) = mk hOre x y :=
  (mk_eq_mk_iff hOre).mpr ⟨1, z, by simp, by simp⟩

/-- Any fraction `mk hOre x x` with equal numerator and denominator equals `mk hOre 1 1`. -/
@[simp, grind =]
lemma mk_self (x : M) :
    mk hOre x x = mk hOre 1 1 := by
  simpa using mk_mul_right hOre 1 1 x

/-- The identity element $[1, 1]$ of `OreGroup`. -/
instance instOne : One (OreGroup M hOre) where
  one := mk hOre 1 1

/-- The inverse operation $[x, y]^{-1} = [y, x]$ on `OreGroup`. -/
instance instInv : Inv (OreGroup M hOre) where
  inv := Quotient.map (fun p : M × M ↦ (p.2, p.1)) (by
    rintro ⟨x, y⟩ ⟨x', y'⟩ ⟨u, v, h1, h2⟩
    exact ⟨u, v, h2, h1⟩)

/-- Representation of the identity element `1 : OreGroup M hOre` as `mk hOre 1 1`. -/
lemma one_eq_mk : (1 : OreGroup M hOre) = mk hOre 1 1 :=
  rfl

/-- The fraction `mk hOre 1 1` is the multiplicative identity of `OreGroup M hOre`. -/
@[simp, grind =]
lemma mk_one_one : mk hOre 1 1 = 1 :=
  rfl

/-- Inversion in `OreGroup M hOre` swaps numerator and denominator of `mk hOre x y`. -/
@[simp, grind =]
lemma inv_mk (x y : M) : (mk hOre x y)⁻¹ = mk hOre y x :=
  rfl

/-- Underlying map of the group homomorphism `OreGroup.liftHom` induced by $f : M \to^* G$. -/
noncomputable def liftFun {G : Type*} [Group G] (f : M →* G) : OreGroup M hOre → G :=
  Quotient.lift (fun p : M × M ↦ f p.1 * (f p.2)⁻¹) (by
    exact fun _ _ hpq ↦ eq_of_rel_of_mul_right hOre (fun p ↦ f p.1 * (f p.2)⁻¹)
      (fun _ _ _ ↦ by simp [map_mul, mul_assoc]) hpq)

/-- Evaluation of `OreGroup.liftFun` on a fraction `mk hOre x y` as `f x * (f y)⁻¹`. -/
@[simp, grind =]
lemma liftFun_mk {G : Type*} [Group G] (f : M →* G) (x y : M) :
    liftFun hOre f (mk hOre x y) = f x * (f y)⁻¹ :=
  rfl

end QuotientBasics

section GroupStructure

variable {M : Type*} [Monoid M] [IsLeftCancelMul M] (hOre : Monoid.HasRightOreProperty M)

private lemma mk_mul_eq_of_mul_eq {x y x' y' u₁ v₁ u₂ v₂ : M}
    (h₁ : y * u₁ = x' * v₁) (h₂ : y * u₂ = x' * v₂) :
    mk hOre (x * u₁) (y' * v₁) = mk hOre (x * u₂) (y' * v₂) := by
  obtain ⟨p, q, hpq⟩ := hOre u₁ u₂
  have hv : v₁ * p = v₂ * q := by
    apply mul_left_cancel (a := x')
    calc
      x' * (v₁ * p) = (x' * v₁) * p := (mul_assoc _ _ _).symm
      _ = (y * u₁) * p := by rw [← h₁]
      _ = y * (u₁ * p) := mul_assoc _ _ _
      _ = y * (u₂ * q) := by rw [hpq]
      _ = (y * u₂) * q := (mul_assoc _ _ _).symm
      _ = (x' * v₂) * q := by rw [h₂]
      _ = x' * (v₂ * q) := mul_assoc _ _ _
  exact (mk_eq_mk_iff hOre).mpr ⟨p, q, by simp [mul_assoc, hpq], by simp [mul_assoc, hv]⟩

/-- Raw multiplication on pairs $(x, y), (x', y') \in M \times M$ valued in `OreGroup`. -/
noncomputable def mulPair (p q : M × M) : OreGroup M hOre :=
  mk hOre (p.1 * (hOre p.2 q.1).choose) (q.2 * (hOre p.2 q.1).choose_spec.choose)

omit [IsLeftCancelMul M] in
/-- Definitional unfolding of `OreGroup.mulPair`. -/
lemma mulPair_def (p q : M × M) :
    mulPair hOre p q =
      mk hOre (p.1 * (hOre p.2 q.1).choose) (q.2 * (hOre p.2 q.1).choose_spec.choose) :=
  rfl

private lemma mulPair_eq_of_mul_eq {x y x' y' u v : M} (h : y * u = x' * v) :
    mulPair hOre (x, y) (x', y') = mk hOre (x * u) (y' * v) :=
  mk_mul_eq_of_mul_eq hOre (hOre y x').choose_spec.choose_spec h

private lemma mulPair_mul_right_left (x y z x' y' : M) :
    mulPair hOre (x * z, y * z) (x', y') = mulPair hOre (x, y) (x', y') := by
  obtain ⟨u, v, huv⟩ := hOre (y * z) x'
  have huv' : y * (z * u) = x' * v := by simpa [mul_assoc] using huv
  rw [mulPair_eq_of_mul_eq hOre huv, mulPair_eq_of_mul_eq hOre huv', mul_assoc]

private lemma mulPair_mul_right_right (x y x' y' z : M) :
    mulPair hOre (x, y) (x' * z, y' * z) = mulPair hOre (x, y) (x', y') := by
  obtain ⟨u, v, huv⟩ := hOre y (x' * z)
  have huv' : y * u = x' * (z * v) := by simpa [mul_assoc] using huv
  rw [mulPair_eq_of_mul_eq hOre huv, mulPair_eq_of_mul_eq hOre huv', mul_assoc]

private lemma mulPair_congr {p₁ p₂ q₁ q₂ : M × M}
    (hp : (rel M hOre).r p₁ p₂) (hq : (rel M hOre).r q₁ q₂) :
    mulPair hOre p₁ q₁ = mulPair hOre p₂ q₂ := by
  have h1 : mulPair hOre p₁ q₁ = mulPair hOre p₂ q₁ :=
    eq_of_rel_of_mul_right hOre (fun p ↦ mulPair hOre p q₁)
      (fun x y z ↦ mulPair_mul_right_left hOre x y z q₁.1 q₁.2) hp
  have h2 : mulPair hOre p₂ q₁ = mulPair hOre p₂ q₂ :=
    eq_of_rel_of_mul_right hOre (fun q ↦ mulPair hOre p₂ q)
      (fun x' y' z ↦ mulPair_mul_right_right hOre p₂.1 p₂.2 x' y' z) hq
  exact h1.trans h2

/-- Fraction composition `OreGroup.comp` on `OreGroup`, defined by
$\mathrm{comp}([x, y], [x', y']) = [x u, y' v]$ whenever $y u = x' v$. -/
noncomputable def comp : OreGroup M hOre → OreGroup M hOre → OreGroup M hOre :=
  Quotient.lift₂ (mulPair hOre) (by exact fun _ _ _ _ hp hq ↦ mulPair_congr hOre hp hq)

/-- Multiplication on `OreGroup` given by `OreGroup.comp`. -/
noncomputable instance instMul : Mul (OreGroup M hOre) where
  mul := comp hOre

/-- Fraction composition $[x, y] \cdot [x', y']$ in `OreGroup` equals $[x u, y' v]$ for any
common right multiple $y u = x' v$. -/
theorem comp_mk_of_mul_eq {x y x' y' u v : M} (h : y * u = x' * v) :
    comp hOre (mk hOre x y) (mk hOre x' y') = mk hOre (x * u) (y' * v) :=
  mulPair_eq_of_mul_eq hOre h

/-- Product $[x, y] \cdot [x', y']$ in `OreGroup` equals $[x u, y' v]$ for any common right
multiple $y u = x' v$. -/
theorem mk_mul_mk_of_mul_eq {x y x' y' u v : M} (h : y * u = x' * v) :
    mk hOre x y * mk hOre x' y' = mk hOre (x * u) (y' * v) :=
  comp_mk_of_mul_eq hOre h

/-- Middle-cancellation product formula `mk hOre x y * mk hOre y z = mk hOre x z`. -/
@[simp, grind =]
lemma mk_mul_mk_cancel (x y z : M) :
    mk hOre x y * mk hOre y z = mk hOre x z := by
  simpa using mk_mul_mk_of_mul_eq hOre (x := x) (y := y) (x' := y) (y' := z)
    (u := 1) (v := 1) rfl

/-- The group structure on `OreGroup` for a left-cancellative right Ore monoid $M$. -/
noncomputable instance instGroup : Group (OreGroup M hOre) where
  mul_assoc g₁ g₂ g₃ := by
    induction g₁ using ind_mk with | hmk x₁ y₁ =>
    induction g₂ using ind_mk with | hmk x₂ y₂ =>
    induction g₃ using ind_mk with | hmk x₃ y₃ =>
      obtain ⟨u₁, v₁, h₁⟩ := hOre y₁ x₂
      obtain ⟨u₂, v₂, h₂⟩ := hOre (y₂ * v₁) x₃
      have h₂' : y₂ * (v₁ * u₂) = x₃ * v₂ := by simpa [mul_assoc] using h₂
      have h₃ : y₁ * (u₁ * u₂) = (x₂ * (v₁ * u₂)) * 1 := by
        calc
          y₁ * (u₁ * u₂) = (y₁ * u₁) * u₂ := (mul_assoc _ _ _).symm
          _ = (x₂ * v₁) * u₂ := by rw [h₁]
          _ = (x₂ * (v₁ * u₂)) * 1 := by simp [mul_assoc]
      rw [mk_mul_mk_of_mul_eq hOre h₁, mk_mul_mk_of_mul_eq hOre h₂,
        mk_mul_mk_of_mul_eq hOre h₂', mk_mul_mk_of_mul_eq hOre h₃]
      simp [mul_assoc]
  one_mul g := by
    induction g using ind_mk with | hmk x y =>
      have h : (1 : M) * x = x * 1 := by simp
      rw [one_eq_mk, mk_mul_mk_of_mul_eq hOre h, one_mul, mul_one]
  mul_one g := by
    induction g using ind_mk with | hmk x y =>
      have h : y * 1 = (1 : M) * y := by simp
      rw [one_eq_mk, mk_mul_mk_of_mul_eq hOre h, mul_one, one_mul]
  inv_mul_cancel g := by
    induction g using ind_mk with | hmk x y =>
      rw [inv_mk, mk_mul_mk_cancel, mk_self, mk_one_one]

/-- The canonical monoid homomorphism $\iota : M \to^* \mathrm{OreGroup}(M)$ sending
$x \mapsto [x, 1]$. -/
noncomputable def of : M →* OreGroup M hOre where
  toFun x := mk hOre x 1
  map_one' := rfl
  map_mul' x y := by
    have h : (1 : M) * y = y * 1 := by simp
    symm
    simpa using mk_mul_mk_of_mul_eq hOre (x := x) (y := 1) (x' := y) (y' := 1) h

/-- Definitional unfolding of `OreGroup.of`. -/
lemma of_def :
    (of hOre : M → OreGroup M hOre) = fun x ↦ mk hOre x 1 :=
  rfl

/-- The canonical monoid homomorphism `OreGroup.of` sends `x : M` to `mk hOre x 1`. -/
@[simp, grind =]
lemma of_apply (x : M) : of hOre x = mk hOre x 1 :=
  rfl

/-- Every fraction $[x, y] \in \mathrm{OreGroup}(M)$ decomposes as $\iota(x) \iota(y)^{-1}$. -/
theorem mk_eq_of_mul_inv (x y : M) : mk hOre x y = of hOre x * (of hOre y)⁻¹ := by
  rw [of_apply, of_apply, inv_mk, mk_mul_mk_cancel]

/-- The canonical map $\iota : M \to^* \mathrm{OreGroup}(M)$ is injective if and only if $M$ is
right-cancellative. -/
theorem injective_of_iff : Function.Injective (of hOre) ↔ IsRightCancelMul M := by
  constructor
  · intro hinj
    refine ⟨fun x z y hxy ↦ hinj ?_⟩
    exact (mk_eq_mk_iff hOre).mpr ⟨x, x, hxy, rfl⟩
  · intro hrc x y hxy
    rcases (mk_eq_mk_iff hOre).mp hxy with ⟨u, v, huv, h1⟩
    have huv_eq : u = v := by simpa using h1
    subst huv_eq
    exact mul_right_cancel huv

/-- The group homomorphism $\mathrm{OreGroup}(M) \to^* G$ induced by a monoid homomorphism
$f : M \to^* G$. -/
noncomputable def liftHom {G : Type*} [Group G] (f : M →* G) : OreGroup M hOre →* G where
  toFun := liftFun hOre f
  map_one' := by rw [one_eq_mk, liftFun_mk, map_one, inv_one, mul_one]
  map_mul' g₁ g₂ := by
    induction g₁, g₂ using ind₂_mk with
    | hmk x₁ y₁ x₂ y₂ =>
      obtain ⟨u, v, huv⟩ := hOre y₁ x₂
      rw [mk_mul_mk_of_mul_eq hOre huv, liftFun_mk, liftFun_mk, liftFun_mk]
      have hf : f y₁ * f u = f x₂ * f v := by simpa [map_mul] using congr_arg f huv
      have hfu : f u * (f v)⁻¹ = (f y₁)⁻¹ * f x₂ := by
        rw [mul_inv_eq_iff_eq_mul, mul_assoc, eq_inv_mul_iff_mul_eq, hf]
      calc
        f (x₁ * u) * (f (y₂ * v))⁻¹ = f x₁ * (f u * (f v)⁻¹) * (f y₂)⁻¹ := by
          simp [map_mul, mul_assoc]
        _ = f x₁ * ((f y₁)⁻¹ * f x₂) * (f y₂)⁻¹ := by rw [hfu]
        _ = (f x₁ * (f y₁)⁻¹) * (f x₂ * (f y₂)⁻¹) := by group

/-- Definitional unfolding of `OreGroup.liftHom`. -/
lemma liftHom_def {G : Type*} [Group G] (f : M →* G) :
    (liftHom hOre f : OreGroup M hOre → G) = liftFun hOre f :=
  rfl

/-- Evaluation of the universal group homomorphism `OreGroup.liftHom` on `mk hOre x y`. -/
@[simp, grind =]
lemma liftHom_mk {G : Type*} [Group G] (f : M →* G) (x y : M) :
    liftHom hOre f (mk hOre x y) = f x * (f y)⁻¹ :=
  rfl

/-- Compatibility `liftHom hOre f (of hOre x) = f x` on images of `M`. -/
@[grind =]
lemma liftHom_of {G : Type*} [Group G] (f : M →* G) (x : M) :
    liftHom hOre f (of hOre x) = f x := by
  rw [of_apply, liftHom_mk, map_one, inv_one, mul_one]

/-- Universal property of $\mathrm{OreGroup}(M)$: for any group $G$, monoid homomorphisms
$M \to^* G$ correspond bijectively to group homomorphisms $\mathrm{OreGroup}(M) \to^* G$ via
precomposition with `OreGroup.of`. -/
noncomputable def lift {G : Type*} [Group G] : (M →* G) ≃ (OreGroup M hOre →* G) where
  toFun := liftHom hOre
  invFun φ := φ.comp (of hOre)
  left_inv f := by ext x; simp
  right_inv φ := by
    ext g
    induction g using ind_mk with | hmk x y =>
      rw [mk_eq_of_mul_inv, map_mul, map_inv, map_mul, map_inv, liftHom_of, liftHom_of]
      rfl

/-- Definitional unfolding of `OreGroup.lift`. -/
lemma lift_def {G : Type*} [Group G] (f : M →* G) :
    lift hOre f = liftHom hOre f :=
  rfl

/-- Evaluation of `OreGroup.lift` via `OreGroup.liftHom`. -/
@[simp, grind =]
lemma lift_apply {G : Type*} [Group G] (f : M →* G) (g : OreGroup M hOre) :
    lift hOre f g = liftHom hOre f g :=
  rfl

/-- Evaluation of `(OreGroup.lift hOre).symm` by precomposition with `OreGroup.of`. -/
@[simp, grind =]
lemma lift_symm_apply {G : Type*} [Group G] (φ : OreGroup M hOre →* G) :
    (lift hOre).symm φ = φ.comp (of hOre) :=
  rfl

/-- Canonical monoid homomorphism $M^{\mathrm{op}} \to (\mathrm{OreGroup}(M))^{\mathrm{op}}$
induced by `OreGroup.of`. -/
noncomputable def toOpOreGroupHom : Mᵐᵒᵖ →* (OreGroup M hOre)ᵐᵒᵖ where
  toFun r := MulOpposite.op (of hOre r.unop)
  map_one' := by simp only [MulOpposite.unop_one, map_one, MulOpposite.op_one]
  map_mul' r₁ r₂ := by simp only [MulOpposite.unop_mul, map_mul, MulOpposite.op_mul]

/-- Evaluation of `OreGroup.toOpOreGroupHom` at `r : Mᵐᵒᵖ`. -/
@[simp, grind =]
lemma toOpOreGroupHom_apply (r : Mᵐᵒᵖ) :
    toOpOreGroupHom hOre r = MulOpposite.op (of hOre r.unop) :=
  rfl

/-- Monoid homomorphism mapping every element of $\top \le M^{\mathrm{op}}$ to its unit in
$((\mathrm{OreGroup}(M))^{\mathrm{op}})^\times$. -/
noncomputable def toOpOreGroupUnitsHom :
    (⊤ : Submonoid Mᵐᵒᵖ) →* ((OreGroup M hOre)ᵐᵒᵖ)ˣ where
  toFun s :=
    { val := toOpOreGroupHom hOre s.1
      inv := (toOpOreGroupHom hOre s.1)⁻¹
      val_inv := mul_inv_cancel _
      inv_val := inv_mul_cancel _ }
  map_one' := by ext; simp only [Submonoid.coe_one, map_one, Units.val_one]
  map_mul' s₁ s₂ := by ext; simp only [Submonoid.coe_mul, map_mul, Units.val_mul]

/-- Underlying value of `OreGroup.toOpOreGroupUnitsHom` in `(OreGroup M hOre)ᵐᵒᵖ`. -/
@[simp, grind =]
lemma val_toOpOreGroupUnitsHom (s : (⊤ : Submonoid Mᵐᵒᵖ)) :
    (toOpOreGroupUnitsHom hOre s : (OreGroup M hOre)ᵐᵒᵖ) = toOpOreGroupHom hOre s.1 :=
  rfl

end GroupStructure

section OppositeOreUnits

variable {M : Type*} [Monoid M] [OreLocalization.OreSet (⊤ : Submonoid Mᵐᵒᵖ)]

open scoped OreLocalization

/-- Canonical monoid homomorphism sending $x \in M$ to the unit
$(x^{\mathrm{op}} /_{\mathrm{o}} 1)^{\mathrm{op}}$ in the opposite of the left Ore localization of
$M^{\mathrm{op}}$ at $\top$. -/
noncomputable def toOreLocalizationUnitsHom :
    M →* (((Mᵐᵒᵖ)[(⊤ : Submonoid Mᵐᵒᵖ)⁻¹])ᵐᵒᵖ)ˣ where
  toFun x :=
    let u := OreLocalization.numeratorUnit
      (⟨MulOpposite.op x, Submonoid.mem_top _⟩ : (⊤ : Submonoid Mᵐᵒᵖ))
    { val := MulOpposite.op u.val
      inv := MulOpposite.op u.inv
      val_inv := by rw [← MulOpposite.op_mul, u.inv_val, MulOpposite.op_one]
      inv_val := by rw [← MulOpposite.op_mul, u.val_inv, MulOpposite.op_one] }
  map_one' := by ext; simp [OreLocalization.numeratorUnit, ← OreLocalization.one_def]
  map_mul' x y := by
    ext
    simp [OreLocalization.numeratorUnit, ← MulOpposite.op_mul, OreLocalization.mul_div_one]

/-- Underlying value of `OreGroup.toOreLocalizationUnitsHom` at `x : M`. -/
@[simp, grind =]
lemma val_toOreLocalizationUnitsHom (x : M) :
    (toOreLocalizationUnitsHom x : (((Mᵐᵒᵖ)[(⊤ : Submonoid Mᵐᵒᵖ)⁻¹])ᵐᵒᵖ)ˣ).val =
      MulOpposite.op (OreLocalization.numeratorHom (MulOpposite.op x)) :=
  rfl

end OppositeOreUnits

section OppositeOreEquiv

variable {M : Type*} [Monoid M] [IsLeftCancelMul M]
  [OreLocalization.OreSet (⊤ : Submonoid Mᵐᵒᵖ)] (hOre : Monoid.HasRightOreProperty M)

open scoped OreLocalization

/-- Group-universal monoid homomorphism from `OreGroup` to the opposite of the left Ore
localization of $M^{\mathrm{op}}$ at $\top$, induced via `OreGroup.lift`. -/
noncomputable def toOreLocalizationHom :
    OreGroup M hOre →* ((Mᵐᵒᵖ)[(⊤ : Submonoid Mᵐᵒᵖ)⁻¹])ᵐᵒᵖ :=
  (Units.coeHom _).comp (lift hOre toOreLocalizationUnitsHom)

/-- Evaluation of `OreGroup.toOreLocalizationHom` on a right fraction `mk hOre x y`. -/
@[simp, grind =]
lemma toOreLocalizationHom_mk (x y : M) :
    toOreLocalizationHom hOre (mk hOre x y) =
      MulOpposite.op (MulOpposite.op x /ₒ ⟨MulOpposite.op y, Submonoid.mem_top _⟩) := by
  simp only [toOreLocalizationHom, MonoidHom.comp_apply, Units.coeHom_apply, lift_apply,
    liftHom_mk, Units.val_mul]
  have hinv : ((toOreLocalizationUnitsHom y)⁻¹ :
      (((Mᵐᵒᵖ)[(⊤ : Submonoid Mᵐᵒᵖ)⁻¹])ᵐᵒᵖ)ˣ).val =
      MulOpposite.op ((1 : Mᵐᵒᵖ) /ₒ ⟨MulOpposite.op y, Submonoid.mem_top _⟩) := rfl
  rw [hinv]
  simp [toOreLocalizationUnitsHom, OreLocalization.numeratorUnit,
    ← MulOpposite.op_mul, OreLocalization.mul_div_one]

/-- Universal monoid homomorphism from the opposite of the left Ore localization of
$M^{\mathrm{op}}$ at $\top$ to `OreGroup`, induced via `OreLocalization.universalMulHom`. -/
noncomputable def ofOreLocalizationHom :
    ((Mᵐᵒᵖ)[(⊤ : Submonoid Mᵐᵒᵖ)⁻¹])ᵐᵒᵖ →* OreGroup M hOre where
  toFun z := (OreLocalization.universalMulHom (toOpOreGroupHom hOre)
    (toOpOreGroupUnitsHom hOre) (fun s ↦ (val_toOpOreGroupUnitsHom hOre s).symm) z.unop).unop
  map_one' := by simp
  map_mul' z₁ z₂ := by rw [MulOpposite.unop_mul, map_mul, MulOpposite.unop_mul]

/-- Evaluation of `OreGroup.ofOreLocalizationHom` on an opposite left Ore fraction `op (r /ₒ s)`. -/
@[simp, grind =]
lemma ofOreLocalizationHom_op_oreDiv (r : Mᵐᵒᵖ) (s : (⊤ : Submonoid Mᵐᵒᵖ)) :
    ofOreLocalizationHom hOre (MulOpposite.op (r /ₒ s)) = mk hOre r.unop s.1.unop := by
  simp only [ofOreLocalizationHom, MonoidHom.coe_mk, OneHom.coe_mk, MulOpposite.unop_op]
  exact (mk_eq_of_mul_inv hOre r.unop s.1.unop).symm

/-- Canonical multiplicative isomorphism between the group of right fractions `OreGroup` of a
left-cancellative right Ore monoid $M$ and the opposite of the left `OreLocalization` of
$M^{\mathrm{op}}$ at $\top$. -/
noncomputable def mulEquivOreLocalization :
    OreGroup M hOre ≃* ((Mᵐᵒᵖ)[(⊤ : Submonoid Mᵐᵒᵖ)⁻¹])ᵐᵒᵖ where
  toFun := toOreLocalizationHom hOre
  invFun := ofOreLocalizationHom hOre
  left_inv g := by
    induction g using ind_mk with | hmk x y =>
      rw [toOreLocalizationHom_mk, ofOreLocalizationHom_op_oreDiv]
      rfl
  right_inv z := by
    induction z using MulOpposite.rec' with | h q =>
    induction q using OreLocalization.ind with | _ r s =>
      rw [ofOreLocalizationHom_op_oreDiv, toOreLocalizationHom_mk]
      have hs : (⟨MulOpposite.op s.1.unop, Submonoid.mem_top _⟩ : (⊤ : Submonoid Mᵐᵒᵖ)) = s :=
        Subtype.ext (MulOpposite.op_unop s.1)
      rw [hs, MulOpposite.op_unop]
  map_mul' := (toOreLocalizationHom hOre).map_mul

/-- Definitional unfolding of `OreGroup.mulEquivOreLocalization` as a monoid homomorphism. -/
lemma mulEquivOreLocalization_def :
    (mulEquivOreLocalization hOre : OreGroup M hOre →* ((Mᵐᵒᵖ)[(⊤ : Submonoid Mᵐᵒᵖ)⁻¹])ᵐᵒᵖ) =
      toOreLocalizationHom hOre :=
  rfl

/-- Evaluation of `OreGroup.mulEquivOreLocalization` on a right fraction `OreGroup.mk`. -/
@[simp, grind =]
lemma mulEquivOreLocalization_mk (x y : M) :
    mulEquivOreLocalization hOre (mk hOre x y) =
      MulOpposite.op (MulOpposite.op x /ₒ ⟨MulOpposite.op y, Submonoid.mem_top _⟩) :=
  toOreLocalizationHom_mk hOre x y

/-- Evaluation of `OreGroup.mulEquivOreLocalization` on `OreGroup.of`. -/
@[grind =]
lemma mulEquivOreLocalization_of (x : M) :
    mulEquivOreLocalization hOre (of hOre x) =
      MulOpposite.op (OreLocalization.numeratorHom (MulOpposite.op x)) := by
  rw [of_apply, mulEquivOreLocalization_mk]
  rfl

/-- Evaluation of `(OreGroup.mulEquivOreLocalization hOre).symm` on an opposite fraction. -/
@[simp, grind =]
lemma mulEquivOreLocalization_symm_op_oreDiv (r : Mᵐᵒᵖ) (s : (⊤ : Submonoid Mᵐᵒᵖ)) :
    (mulEquivOreLocalization hOre).symm (MulOpposite.op (r /ₒ s)) =
      mk hOre r.unop s.1.unop :=
  ofOreLocalizationHom_op_oreDiv hOre r s

end OppositeOreEquiv

end OreGroup
