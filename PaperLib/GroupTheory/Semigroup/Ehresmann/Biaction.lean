module

public import PaperLib.CategoryTheory.Groupoid.PartialCategory
public import PaperLib.GroupTheory.Semigroup.Ehresmann.Basic

/-!
# Ehresmann Biactions and the Pseudoproduct Construction

Associative single-sorted partial categories induced by Ehresmann semigroups, partial groupoids
induced by inverse semigroups, Ehresmann biactions on partial categories
(`PaperLib.CategoryTheory.EhresmannBiaction`, axioms `(E1)–(E6)` of Lawson 1991, J. Algebra
**141**, 422–462), the pseudoproduct reconstruction
`PaperLib.CategoryTheory.EhresmannBiaction.toEhresmannSemigroup`, and `[Nontrivial]` witnesses on
`Semigroup.BicyclicMonoid`.

## Main declarations

- `PaperLib.EhresmannSemigroup.toPartialCategory`,
  `PaperLib.EhresmannSemigroup.toPartialCategory_comp?_of_eq`,
  `PaperLib.EhresmannSemigroup.toPartialCategory_comp?_of_ne`,
  `PaperLib.EhresmannSemigroup.toPartialCategory_comp_iff`,
  `PaperLib.EhresmannSemigroup.toPartialCategory_comp`,
  `PaperLib.EhresmannSemigroup.toPartialCategory_dom`,
  `PaperLib.EhresmannSemigroup.toPartialCategory_ran`,
  `PaperLib.EhresmannSemigroup.toPartialCategory_isIdentity_iff`,
  `PaperLib.EhresmannSemigroup.mul_eq_restricted_comp`: restricted partial category of an Ehresmann
  semigroup and decomposition of multiplication into restricted composition.
- `PaperLib.InverseSemigroup.toPartialGroupoid`,
  `PaperLib.InverseSemigroup.toPartialGroupoid_inv`,
  `PaperLib.InverseSemigroup.toPartialGroupoid_toPartialCategory`: partial groupoid of an inverse
  semigroup and compatibility with `PaperLib.EhresmannSemigroup.toPartialCategory`.
- `PaperLib.CategoryTheory.EhresmannBiaction`,
  `PaperLib.CategoryTheory.EhresmannBiaction.idLE`,
  `PaperLib.CategoryTheory.EhresmannBiaction.comp_lAct`,
  `PaperLib.CategoryTheory.EhresmannBiaction.comp_rAct`,
  `PaperLib.EhresmannSemigroup.toEhresmannBiaction`: Ehresmann biaction structure encoding
  `(E1)–(E6)` and canonical biaction of an Ehresmann semigroup on its restricted partial category.
- `PaperLib.CategoryTheory.EhresmannBiaction.pseudoMul`,
  `PaperLib.CategoryTheory.EhresmannBiaction.pseudoMul_id_left`,
  `PaperLib.CategoryTheory.EhresmannBiaction.pseudoMul_id_right`,
  `PaperLib.CategoryTheory.EhresmannBiaction.toSemigroup`,
  `PaperLib.CategoryTheory.EhresmannBiaction.toEhresmannSemigroup`,
  `PaperLib.CategoryTheory.EhresmannBiaction.projections_toEhresmannSemigroup`,
  `PaperLib.CategoryTheory.EhresmannBiaction.toEhresmannSemigroup_toPartialCategory`,
  `PaperLib.CategoryTheory.EhresmannBiaction.toEhresmannSemigroup_toEhresmannBiaction`,
  `PaperLib.EhresmannSemigroup.toEhresmannBiaction_toSemigroup`,
  `PaperLib.EhresmannSemigroup.toEhresmannBiaction_toEhresmannSemigroup`: pseudoproduct
  reconstruction of an Ehresmann semigroup from an Ehresmann biaction and round-trip identities.
- `PaperLib.EhresmannSemigroup.bicyclicEhresmannBiaction`,
  `PaperLib.EhresmannSemigroup.bicyclic_not_comp_p_p`,
  `PaperLib.EhresmannSemigroup.bicyclic_lAct_idem_one_p`,
  `PaperLib.EhresmannSemigroup.bicyclic_pseudoMul_not_comm`,
  `PaperLib.InverseSemigroup.bicyclic_toPartialGroupoid_not_comp_p_p`,
  `PaperLib.InverseSemigroup.bicyclic_toPartialGroupoid_inv_p`: concrete `[Nontrivial]` witnesses
  on `Semigroup.BicyclicMonoid`.

## References

- V. Gould and C. Hollings, *Restriction Semigroups and Inductive Constellations*, Comm. Algebra
  **38** (2009), no. 1, 261–287.
- M. V. Lawson, *Semigroups and ordered categories. I. The reduced case*, J. Algebra **141**
  (1991), no. 2, 422–462.
- M. V. Lawson, *Inverse Semigroups: The Theory of Partial Symmetries*, World Scientific (1998).
-/

public section

universe u

namespace PaperLib

/-! ### 1. Restricted Partial Category of an Ehresmann Semigroup -/

namespace EhresmannSemigroup

section ToPartialCategory

private lemma dom_mul_of_starOp_eq_plusOp {S : Type u} [Semigroup S] [EhresmannSemigroup S]
    {a b : S} (h : starOp a = plusOp b) : starOp (a * b) = starOp b := by
  rw [← EhresmannSemigroup.starOp_starOp_mul a b, h, EhresmannSemigroup.plusOp_mul b]

private lemma ran_mul_of_starOp_eq_plusOp {S : Type u} [Semigroup S] [EhresmannSemigroup S]
    {a b : S} (h : starOp a = plusOp b) : plusOp (a * b) = plusOp a := by
  rw [← EhresmannSemigroup.plusOp_mul_plusOp a b, ← h, EhresmannSemigroup.mul_starOp a]

/-- The restricted `PartialCategory` on an `EhresmannSemigroup S`, where composition `a * b` is
defined precisely when `starOp a = plusOp b`, with `dom = starOp` and `ran = plusOp`. -/
@[expose] noncomputable def toPartialCategory (S : Type u) [Semigroup S] [EhresmannSemigroup S] :
    _root_.CategoryTheory.PartialCategory S :=
  let _ := Classical.decEq S
  { comp? := fun a b ↦ if starOp a = plusOp b then some (a * b) else none
    dom := starOp
    ran := plusOp
    comp?_ran_self := fun _ ↦ by simp
    comp?_self_dom := fun _ ↦ by simp
    dom_ran := EhresmannSemigroup.starOp_plusOp
    ran_dom := EhresmannSemigroup.plusOp_starOp
    comp?_isSome_iff := fun a b ↦ by simp [Option.isSome_ite]
    ran_comp := fun a b z h ↦ by
      by_cases hab : starOp a = plusOp b
      · simp only [hab, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact ran_mul_of_starOp_eq_plusOp hab
      · simp [hab] at h
    dom_comp := fun a b z h ↦ by
      by_cases hab : starOp a = plusOp b
      · simp only [hab, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact dom_mul_of_starOp_eq_plusOp hab
      · simp [hab] at h
    comp?_assoc := fun a b c ↦ by
      by_cases hbc : starOp b = plusOp c
      · simp only [hbc, ↓reduceIte, Option.bind_some, ran_mul_of_starOp_eq_plusOp hbc]
        by_cases hab : starOp a = plusOp b
        · simp [hab, dom_mul_of_starOp_eq_plusOp hab, hbc, mul_assoc]
        · simp [hab]
      · simp only [hbc, ↓reduceIte, Option.bind_none]
        by_cases hab : starOp a = plusOp b
        · simp [hab, dom_mul_of_starOp_eq_plusOp hab, hbc]
        · simp [hab] }

section Lemmas
variable {S : Type u} [Semigroup S] [EhresmannSemigroup S]

/-- When `starOp a = plusOp b`, `(toPartialCategory S).comp? a b` is `some (a * b)`. -/
@[simp] theorem toPartialCategory_comp?_of_eq {a b : S} (h : starOp a = plusOp b) :
    (toPartialCategory S).comp? a b = some (a * b) := by
  simp [toPartialCategory, h]

/-- When `starOp a ≠ plusOp b`, `(toPartialCategory S).comp? a b` is `none`. -/
@[simp] theorem toPartialCategory_comp?_of_ne {a b : S} (h : starOp a ≠ plusOp b) :
    (toPartialCategory S).comp? a b = none := by
  simp [toPartialCategory, h]

/-- Composability in `toPartialCategory S` is equivalent to `starOp a = plusOp b`. -/
@[simp, grind =] theorem toPartialCategory_comp_iff {a b : S} :
    (toPartialCategory S).Comp a b ↔ starOp a = plusOp b := by
  rw [_root_.CategoryTheory.PartialCategory.comp_iff_isSome]
  by_cases h : starOp a = plusOp b
  · rw [toPartialCategory_comp?_of_eq h]; simp [h]
  · rw [toPartialCategory_comp?_of_ne h]; simp [h]

/-- Totalized composition in `toPartialCategory S` is semigroup multiplication. -/
@[simp, grind =] theorem toPartialCategory_comp {a b : S} (h : (toPartialCategory S).Comp a b) :
    (toPartialCategory S).comp a b h = a * b :=
  (toPartialCategory S).comp_eq_of_comp?_eq_some
    (toPartialCategory_comp?_of_eq (toPartialCategory_comp_iff.mp h)) h

/-- The domain map of `toPartialCategory S` is `starOp`. -/
@[simp, grind =] theorem toPartialCategory_dom (a : S) :
    (toPartialCategory S).dom a = starOp a :=
  rfl

/-- The range map of `toPartialCategory S` is `plusOp`. -/
@[simp, grind =] theorem toPartialCategory_ran (a : S) :
    (toPartialCategory S).ran a = plusOp a :=
  rfl

/-- The identities of `toPartialCategory S` coincide with `projections S`. -/
@[simp, grind =] theorem toPartialCategory_isIdentity_iff {e : S} :
    (toPartialCategory S).IsIdentity e ↔ e ∈ projections S :=
  Iff.rfl

/-- Restricted factors `x * (starOp x * plusOp y)` and `(starOp x * plusOp y) * y` are
composable in `toPartialCategory S`. -/
theorem toPartialCategory_comp_restricted (x y : S) :
    (toPartialCategory S).Comp (x * (starOp x * plusOp y)) ((starOp x * plusOp y) * y) := by
  rw [toPartialCategory_comp_iff]
  set e : S := starOp x * plusOp y
  have he : e ∈ projections S :=
    mul_mem_projections (starOp_mem_projections x) (plusOp_mem_projections y)
  have h1 : starOp (x * e) = e := by
    rw [← EhresmannSemigroup.starOp_starOp_mul x e,
      starOp_of_mem_projections (mul_mem_projections (starOp_mem_projections x) he)]
    simp only [e, ← mul_assoc, (isIdempotentElem_of_mem_projections (starOp_mem_projections x)).eq]
  have h2 : plusOp (e * y) = e := by
    rw [← EhresmannSemigroup.plusOp_mul_plusOp e y,
      plusOp_of_mem_projections (mul_mem_projections he (plusOp_mem_projections y))]
    simp only [e, mul_assoc, (isIdempotentElem_of_mem_projections (plusOp_mem_projections y)).eq]
  exact h1.trans h2.symm

/-- Decomposition of any product `x * y` in an Ehresmann semigroup as a restricted composition
`(x * (starOp x * plusOp y)) * ((starOp x * plusOp y) * y)` in `toPartialCategory S`. -/
theorem mul_eq_restricted_comp (x y : S)
    (h : (toPartialCategory S).Comp (x * (starOp x * plusOp y)) ((starOp x * plusOp y) * y) :=
      toPartialCategory_comp_restricted x y) :
    x * y = (toPartialCategory S).comp (x * (starOp x * plusOp y))
      ((starOp x * plusOp y) * y) h := by
  rw [toPartialCategory_comp]
  have h1 : (x * starOp x) * starOp x = x * starOp x := by
    rw [mul_assoc, (isIdempotentElem_of_mem_projections (starOp_mem_projections x)).eq]
  have h2 : plusOp y * plusOp y = plusOp y :=
    (isIdempotentElem_of_mem_projections (plusOp_mem_projections y)).eq
  calc x * y = (x * starOp x) * (plusOp y * y) := by nth_rw 1 [← mul_starOp x, ← plusOp_mul y]
    _ = ((x * starOp x) * starOp x) * (plusOp y * y) := by rw [h1]
    _ = x * ((starOp x * (starOp x * plusOp y)) * y) := by simp only [mul_assoc]
    _ = x * ((starOp x * ((plusOp y * plusOp y) * starOp x)) * y) := by
      rw [starOp_mul_plusOp_comm x y, h2]
    _ = x * ((starOp x * (plusOp y * (starOp x * plusOp y))) * y) := by
      rw [mul_assoc (plusOp y) (plusOp y) (starOp x), starOp_mul_plusOp_comm x y]
    _ = (x * (starOp x * plusOp y)) * ((starOp x * plusOp y) * y) := by
      simp only [mul_assoc]

end Lemmas
end ToPartialCategory
end EhresmannSemigroup

/-! ### 2. Partial Groupoid of an Inverse Semigroup -/

namespace InverseSemigroup

/-- Canonical `PartialGroupoid` structure on an `InverseSemigroup S`, with partial multiplication
defined when `star a * a = b * star b` and inversion `inv s = star s`. -/
noncomputable abbrev toPartialGroupoid (S : Type u) [_root_.InverseSemigroup S] :
    _root_.CategoryTheory.PartialGroupoid S :=
  _root_.CategoryTheory.PartialGroupoid.ofInverseSemigroup S

section Lemmas
variable {S : Type u} [_root_.InverseSemigroup S]

/-- When `star a * a = b * star b`, `(toPartialGroupoid S).mul? a b` is `some (a * b)`. -/
theorem toPartialGroupoid_mul?_of_eq {a b : S} (h : star a * a = b * star b) :
    (toPartialGroupoid S).mul? a b = some (a * b) :=
  _root_.CategoryTheory.PartialGroupoid.ofInverseSemigroup_mul?_of_eq h

/-- Composability in `toPartialGroupoid S` is equivalent to `star a * a = b * star b`. -/
theorem toPartialGroupoid_comp_iff {a b : S} :
    (toPartialGroupoid S).Comp a b ↔ star a * a = b * star b :=
  _root_.CategoryTheory.PartialGroupoid.ofInverseSemigroup_comp_iff

/-- Inversion in `toPartialGroupoid S` is `star`. -/
theorem toPartialGroupoid_inv (s : S) :
    (toPartialGroupoid S).inv s = star s :=
  _root_.CategoryTheory.PartialGroupoid.ofInverseSemigroup_inv s

/-- The domain map of `toPartialGroupoid S` is `s ↦ star s * s`. -/
theorem toPartialGroupoid_dom (s : S) :
    (toPartialGroupoid S).dom s = star s * s :=
  _root_.CategoryTheory.PartialGroupoid.ofInverseSemigroup_dom s

/-- The range map of `toPartialGroupoid S` is `s ↦ s * star s`. -/
theorem toPartialGroupoid_ran (s : S) :
    (toPartialGroupoid S).ran s = s * star s :=
  _root_.CategoryTheory.PartialGroupoid.ofInverseSemigroup_ran s

/-- The identities of `toPartialGroupoid S` coincide with `idempotents S`. -/
theorem toPartialGroupoid_isIdentity_iff {e : S} :
    (toPartialGroupoid S).IsIdentity e ↔ e ∈ _root_.InverseSemigroup.idempotents S :=
  _root_.CategoryTheory.PartialGroupoid.ofInverseSemigroup_isIdentity_iff

/-- Passing from `toPartialGroupoid S` to `PartialCategory S` agrees with passing via
`toEhresmannSemigroup S`. -/
theorem toPartialGroupoid_toPartialCategory :
    (toPartialGroupoid S).toPartialCategory =
      (toEhresmannSemigroup S).toPartialCategory := by
  let _ := toEhresmannSemigroup S
  refine _root_.CategoryTheory.PartialCategory.ext
    (funext fun a ↦ funext fun b ↦ ?_) (funext fun a ↦ ?_) (funext fun a ↦ ?_)
  · by_cases h : star a * a = b * star b
    · have he : EhresmannSemigroup.starOp a = EhresmannSemigroup.plusOp b := h
      rw [_root_.CategoryTheory.PartialGroupoid.toPartialCategory_comp?,
        toPartialGroupoid_mul?_of_eq h,
        EhresmannSemigroup.toPartialCategory_comp?_of_eq he]
    · have hne : EhresmannSemigroup.starOp a ≠ EhresmannSemigroup.plusOp b := h
      rw [_root_.CategoryTheory.PartialGroupoid.toPartialCategory_comp?,
        (toPartialGroupoid S).mul?_eq_none_iff.mpr
          (fun hc ↦ h (toPartialGroupoid_comp_iff.mp hc)),
        EhresmannSemigroup.toPartialCategory_comp?_of_ne hne]
  · exact (_root_.CategoryTheory.PartialGroupoid.toPartialCategory_dom _ a).trans
      (toPartialGroupoid_dom a)
  · exact (_root_.CategoryTheory.PartialGroupoid.toPartialCategory_ran _ a).trans
      (toPartialGroupoid_ran a)

end Lemmas
end InverseSemigroup

/-! ### 3. Ehresmann Biactions on Partial Categories (`(E1)–(E6)`) -/

namespace CategoryTheory

/-- An *Ehresmann biaction* on a single-sorted partial category `𝒞 : PartialCategory C`
(Lawson 1991, J. Algebra **141**, 422–462), consisting of a commutative idempotent multiplication
`mulId` on `𝒞.Identities` and left/right actions `lAct`, `rAct` satisfying `(E1)–(E6)`. -/
@[ext] structure EhresmannBiaction {C : Type u} (𝒞 : _root_.CategoryTheory.PartialCategory C) where
  /-- Commutative idempotent product on `𝒞.Identities` `(E1)`. -/
  mulId : 𝒞.Identities → 𝒞.Identities → 𝒞.Identities
  /-- Associativity of `mulId` `(E1)`. -/
  mulId_assoc : ∀ e f g : 𝒞.Identities, mulId (mulId e f) g = mulId e (mulId f g)
  /-- Commutativity of `mulId` `(E1)`. -/
  mulId_comm : ∀ e f : 𝒞.Identities, mulId e f = mulId f e
  /-- Idempotence of `mulId` `(E1)`. -/
  mulId_idem : ∀ e : 𝒞.Identities, mulId e e = e
  /-- Left action of identities on elements of `C`. -/
  lAct : 𝒞.Identities → C → C
  /-- Right action of identities on elements of `C`. -/
  rAct : C → 𝒞.Identities → C
  /-- Left action compatibility with `mulId` `(E2)`. -/
  lAct_mul : ∀ (e f : 𝒞.Identities) (a : C), lAct (mulId e f) a = lAct e (lAct f a)
  /-- Left action of `ranId a` fixes `a` `(E2)`. -/
  lAct_ran_self : ∀ a : C, lAct (𝒞.ranId a) a = a
  /-- Range of `lAct e a` is `mulId e (ranId a)` `(E2)`. -/
  ranId_lAct : ∀ (e : 𝒞.Identities) (a : C), 𝒞.ranId (lAct e a) = mulId e (𝒞.ranId a)
  /-- Right action compatibility with `mulId` `(E2)`. -/
  rAct_mul : ∀ (a : C) (e f : 𝒞.Identities), rAct a (mulId e f) = rAct (rAct a e) f
  /-- Right action of `domId a` fixes `a` `(E2)`. -/
  rAct_dom_self : ∀ a : C, rAct a (𝒞.domId a) = a
  /-- Domain of `rAct a e` is `mulId (domId a) e` `(E2)`. -/
  domId_rAct : ∀ (a : C) (e : 𝒞.Identities), 𝒞.domId (rAct a e) = mulId (𝒞.domId a) e
  /-- Left and right actions commute `(E3)`. -/
  lAct_rAct : ∀ (e : 𝒞.Identities) (a : C) (f : 𝒞.Identities),
    lAct e (rAct a f) = rAct (lAct e a) f
  /-- Left action on an identity agrees with `mulId` `(E4)`. -/
  lAct_of_isIdentity : ∀ (e f : 𝒞.Identities), lAct e f.1 = (mulId e f).1
  /-- Right action on an identity agrees with `mulId` `(E4)`. -/
  rAct_of_isIdentity : ∀ (e f : 𝒞.Identities), rAct e.1 f = (mulId e f).1
  /-- Domain of `lAct e a` lies below `domId a` `(E5)`. -/
  domId_lAct_le : ∀ (e : 𝒞.Identities) (a : C),
    mulId (𝒞.domId (lAct e a)) (𝒞.domId a) = 𝒞.domId (lAct e a)
  /-- Range of `rAct a e` lies below `ranId a` `(E5)`. -/
  ranId_rAct_le : ∀ (a : C) (e : 𝒞.Identities),
    mulId (𝒞.ranId (rAct a e)) (𝒞.ranId a) = 𝒞.ranId (rAct a e)
  /-- Left action distributes over partial composition `(E6)`. -/
  lAct_comp : ∀ (e : 𝒞.Identities) {x y : C} (hxy : 𝒞.Comp x y),
    lAct e (𝒞.comp x y hxy) =
      𝒞.comp (lAct e x) (lAct (𝒞.domId (lAct e x)) y)
        (𝒞.comp_iff_dom_eq_ran.mpr (by
          have h1 : 𝒞.ranId (lAct (𝒞.domId (lAct e x)) y) = 𝒞.domId (lAct e x) := by
            rw [ranId_lAct, show 𝒞.ranId y = 𝒞.domId x from
              Subtype.ext (𝒞.comp_iff_dom_eq_ran.mp hxy).symm, domId_lAct_le]
          exact (congrArg Subtype.val h1).symm))
  /-- Right action distributes over partial composition `(E6)`. -/
  rAct_comp : ∀ {x y : C} (hxy : 𝒞.Comp x y) (e : 𝒞.Identities),
    rAct (𝒞.comp x y hxy) e =
      𝒞.comp (rAct x (𝒞.ranId (rAct y e))) (rAct y e)
        (𝒞.comp_iff_dom_eq_ran.mpr (by
          have h1 : 𝒞.domId (rAct x (𝒞.ranId (rAct y e))) = 𝒞.ranId (rAct y e) := by
            rw [domId_rAct, show 𝒞.domId x = 𝒞.ranId y from
              Subtype.ext (𝒞.comp_iff_dom_eq_ran.mp hxy), mulId_comm, ranId_rAct_le]
          exact congrArg Subtype.val h1))

namespace EhresmannBiaction

section API
variable {C : Type u} {𝒞 : _root_.CategoryTheory.PartialCategory C} (ℬ : EhresmannBiaction 𝒞)

/-- The semilattice partial order on `𝒞.Identities`: `e ≤ f` iff `ℬ.mulId e f = e`. -/
@[expose] def idLE (e f : 𝒞.Identities) : Prop := ℬ.mulId e f = e

lemma idLE_def (e f : 𝒞.Identities) : ℬ.idLE e f = (ℬ.mulId e f = e) := rfl

@[simp, grind =] theorem idLE_iff {e f : 𝒞.Identities} : ℬ.idLE e f ↔ ℬ.mulId e f = e := Iff.rfl

/-- Reflexivity of `idLE`. -/
theorem idLE_refl (e : 𝒞.Identities) : ℬ.idLE e e := ℬ.mulId_idem e

/-- Transitivity of `idLE`. -/
theorem idLE_trans {e f g : 𝒞.Identities} (hef : ℬ.idLE e f) (hfg : ℬ.idLE f g) :
    ℬ.idLE e g := by
  rw [idLE_iff, ← hef, ℬ.mulId_assoc, hfg]

/-- Antisymmetry of `idLE`. -/
theorem idLE_antisymm {e f : 𝒞.Identities} (hef : ℬ.idLE e f) (hfe : ℬ.idLE f e) : e = f :=
  hef.symm.trans ((ℬ.mulId_comm e f).trans hfe)

/-- Composability of the two factors in `(E6)` for `lAct`. -/
lemma comp_lAct (e : 𝒞.Identities) {x y : C} (hxy : 𝒞.Comp x y) :
    𝒞.Comp (ℬ.lAct e x) (ℬ.lAct (𝒞.domId (ℬ.lAct e x)) y) := by
  rw [𝒞.comp_iff_dom_eq_ran]
  have h1 : 𝒞.ranId (ℬ.lAct (𝒞.domId (ℬ.lAct e x)) y) = 𝒞.domId (ℬ.lAct e x) := by
    rw [ℬ.ranId_lAct, show 𝒞.ranId y = 𝒞.domId x from
      Subtype.ext (𝒞.comp_iff_dom_eq_ran.mp hxy).symm, ℬ.domId_lAct_le]
  exact (congrArg Subtype.val h1).symm

/-- Composability of the two factors in `(E6)` for `rAct`. -/
lemma comp_rAct {x y : C} (hxy : 𝒞.Comp x y) (e : 𝒞.Identities) :
    𝒞.Comp (ℬ.rAct x (𝒞.ranId (ℬ.rAct y e))) (ℬ.rAct y e) := by
  rw [𝒞.comp_iff_dom_eq_ran]
  have h1 : 𝒞.domId (ℬ.rAct x (𝒞.ranId (ℬ.rAct y e))) = 𝒞.ranId (ℬ.rAct y e) := by
    rw [ℬ.domId_rAct, show 𝒞.domId x = 𝒞.ranId y from
      Subtype.ext (𝒞.comp_iff_dom_eq_ran.mp hxy), ℬ.mulId_comm, ℬ.ranId_rAct_le]
  exact congrArg Subtype.val h1

end API
end EhresmannBiaction
end CategoryTheory

/-! ### 4. Canonical Ehresmann Biaction of an Ehresmann Semigroup -/

namespace EhresmannSemigroup

/-- Canonical `EhresmannBiaction` of an `EhresmannSemigroup S` on its restricted partial
category `toPartialCategory S`, with `mulId e f = e * f`, `lAct e a = e * a`, and
`rAct a e = a * e`. -/
@[expose] noncomputable def toEhresmannBiaction (S : Type u) [Semigroup S]
    [EhresmannSemigroup S] :
    CategoryTheory.EhresmannBiaction (toPartialCategory S) where
  mulId e f := ⟨e.1 * f.1, toPartialCategory_isIdentity_iff.mpr
    (mul_mem_projections (toPartialCategory_isIdentity_iff.mp e.2)
      (toPartialCategory_isIdentity_iff.mp f.2))⟩
  mulId_assoc e f g := Subtype.ext (mul_assoc e.1 f.1 g.1)
  mulId_comm e f := Subtype.ext (mul_comm_of_mem_projections
    (toPartialCategory_isIdentity_iff.mp e.2) (toPartialCategory_isIdentity_iff.mp f.2))
  mulId_idem e := Subtype.ext
    (isIdempotentElem_of_mem_projections (toPartialCategory_isIdentity_iff.mp e.2)).eq
  lAct e a := e.1 * a
  rAct a e := a * e.1
  lAct_mul e f a := mul_assoc e.1 f.1 a
  lAct_ran_self a := by simp [toPartialCategory_ran]
  ranId_lAct e a := Subtype.ext (by
    simp only [_root_.CategoryTheory.PartialCategory.ranId_coe, toPartialCategory_ran]
    rw [← EhresmannSemigroup.plusOp_mul_plusOp e.1 a]
    exact plusOp_of_mem_projections
      (mul_mem_projections (toPartialCategory_isIdentity_iff.mp e.2) (plusOp_mem_projections a)))
  rAct_mul a e f := (mul_assoc a e.1 f.1).symm
  rAct_dom_self a := by simp [toPartialCategory_dom]
  domId_rAct a e := Subtype.ext (by
    simp only [_root_.CategoryTheory.PartialCategory.domId_coe, toPartialCategory_dom]
    rw [← EhresmannSemigroup.starOp_starOp_mul a e.1]
    exact starOp_of_mem_projections
      (mul_mem_projections (starOp_mem_projections a) (toPartialCategory_isIdentity_iff.mp e.2)))
  lAct_rAct e a f := (mul_assoc e.1 a f.1).symm
  lAct_of_isIdentity _ _ := rfl
  rAct_of_isIdentity _ _ := rfl
  domId_lAct_le e a := Subtype.ext (by
    simp only [_root_.CategoryTheory.PartialCategory.domId_coe, toPartialCategory_dom]
    exact EhresmannSemigroup.starOp_mul_le e.1 a)
  ranId_rAct_le a e := Subtype.ext (by
    simp only [_root_.CategoryTheory.PartialCategory.ranId_coe, toPartialCategory_ran]
    exact EhresmannSemigroup.plusOp_mul_le a e.1)
  lAct_comp e {x y} hxy := by
    simp only [toPartialCategory_comp, toPartialCategory_dom,
      _root_.CategoryTheory.PartialCategory.domId_coe]
    rw [← mul_assoc (e.1 * x) (starOp (e.1 * x)) y, mul_starOp (e.1 * x), mul_assoc]
  rAct_comp {x y} hxy e := by
    simp only [toPartialCategory_comp, toPartialCategory_ran,
      _root_.CategoryTheory.PartialCategory.ranId_coe]
    rw [mul_assoc x (plusOp (y * e.1)) (y * e.1), plusOp_mul (y * e.1), mul_assoc]

/-- Left action in `toEhresmannBiaction S` is left multiplication `e.1 * a`. -/
@[simp, grind =] theorem toEhresmannBiaction_lAct {S : Type u} [Semigroup S]
    [EhresmannSemigroup S] (e : (toPartialCategory S).Identities) (a : S) :
    (toEhresmannBiaction S).lAct e a = e.1 * a := by
  simp [toEhresmannBiaction]

/-- Right action in `toEhresmannBiaction S` is right multiplication `a * e.1`. -/
@[simp, grind =] theorem toEhresmannBiaction_rAct {S : Type u} [Semigroup S]
    [EhresmannSemigroup S] (a : S) (e : (toPartialCategory S).Identities) :
    (toEhresmannBiaction S).rAct a e = a * e.1 := by
  simp [toEhresmannBiaction]

/-- Identity multiplication in `toEhresmannBiaction S` is semigroup multiplication. -/
@[simp, grind =] theorem toEhresmannBiaction_mulId_coe {S : Type u} [Semigroup S]
    [EhresmannSemigroup S] (e f : (toPartialCategory S).Identities) :
    ((toEhresmannBiaction S).mulId e f).1 = e.1 * f.1 := by
  simp [toEhresmannBiaction]

end EhresmannSemigroup

/-! ### 5. Pseudoproduct Reconstruction of an Ehresmann Semigroup -/

namespace CategoryTheory
namespace EhresmannBiaction

section Pseudoproduct
variable {C : Type u} {𝒞 : _root_.CategoryTheory.PartialCategory C} (ℬ : EhresmannBiaction 𝒞)

private lemma comp_congr {a₁ a₂ b₁ b₂ : C} (ha : a₁ = a₂) (hb : b₁ = b₂)
    {h₁ : 𝒞.Comp a₁ b₁} {h₂ : 𝒞.Comp a₂ b₂} :
    𝒞.comp a₁ b₁ h₁ = 𝒞.comp a₂ b₂ h₂ := by
  subst ha; subst hb; rfl

/-- Composability of `ℬ.rAct x e` and `ℬ.lAct e y` for
`e = ℬ.mulId (𝒞.domId x) (𝒞.ranId y)`. -/
lemma comp_pseudoMul (x y : C) :
    𝒞.Comp (ℬ.rAct x (ℬ.mulId (𝒞.domId x) (𝒞.ranId y)))
      (ℬ.lAct (ℬ.mulId (𝒞.domId x) (𝒞.ranId y)) y) := by
  rw [𝒞.comp_iff_dom_eq_ran]
  set e := ℬ.mulId (𝒞.domId x) (𝒞.ranId y)
  have hd : 𝒞.domId (ℬ.rAct x e) = e := by
    rw [ℬ.domId_rAct]
    simp only [e, ← ℬ.mulId_assoc, ℬ.mulId_idem]
  have hr : 𝒞.ranId (ℬ.lAct e y) = e := by
    rw [ℬ.ranId_lAct]
    simp only [e, ℬ.mulId_assoc, ℬ.mulId_idem]
  exact (congrArg Subtype.val hd).trans (congrArg Subtype.val hr).symm

/-- The *pseudoproduct* `x * y = (x · e) ∘ (e · y)` on `C` with
`e = ℬ.mulId (𝒞.domId x) (𝒞.ranId y)` (Lawson 1991, J. Algebra **141**, 422–462). -/
@[expose] def pseudoMul (x y : C) : C :=
  𝒞.comp (ℬ.rAct x (ℬ.mulId (𝒞.domId x) (𝒞.ranId y)))
    (ℬ.lAct (ℬ.mulId (𝒞.domId x) (𝒞.ranId y)) y) (ℬ.comp_pseudoMul x y)

/-- Pseudoproduct of two identities in `𝒞.Identities` equals their `mulId` product. -/
theorem pseudoMul_id_eq {e f : C} (he : 𝒞.IsIdentity e) (hf : 𝒞.IsIdentity f) :
    ℬ.pseudoMul e f = (ℬ.mulId ⟨e, he⟩ ⟨f, hf⟩).1 := by
  have hd : 𝒞.domId e = ⟨e, he⟩ := Subtype.ext he
  have hr : 𝒞.ranId f = ⟨f, hf⟩ := Subtype.ext (𝒞.isIdentity_iff_ran_eq.mp hf)
  set m := ℬ.mulId ⟨e, he⟩ ⟨f, hf⟩
  have hm : ℬ.mulId (𝒞.domId e) (𝒞.ranId f) = m := by rw [hd, hr]
  have h1 : ℬ.rAct e m = m.1 := by
    rw [ℬ.rAct_of_isIdentity ⟨e, he⟩ m]
    exact congrArg Subtype.val (by simp only [m, ← ℬ.mulId_assoc, ℬ.mulId_idem])
  have h2 : ℬ.lAct m f = m.1 := by
    rw [ℬ.lAct_of_isIdentity m ⟨f, hf⟩]
    exact congrArg Subtype.val (by simp only [m, ℬ.mulId_assoc, ℬ.mulId_idem])
  dsimp only [pseudoMul]
  have hcomp : 𝒞.Comp m.1 m.1 := 𝒞.comp_of_isIdentity_self m.2
  have heq : 𝒞.comp (ℬ.rAct e (ℬ.mulId (𝒞.domId e) (𝒞.ranId f)))
      (ℬ.lAct (ℬ.mulId (𝒞.domId e) (𝒞.ranId f)) f) (ℬ.comp_pseudoMul e f) =
      𝒞.comp m.1 m.1 hcomp := by
    congr 1 <;> simp only [hm, h1, h2]
  exact heq.trans (𝒞.comp_left_of_isIdentity m.2 hcomp)

/-- Left action of an identity `e` via the pseudoproduct coincides with `ℬ.lAct ⟨e, he⟩ x`. -/
theorem pseudoMul_id_left {e : C} (he : 𝒞.IsIdentity e) (x : C) :
    ℬ.pseudoMul e x = ℬ.lAct ⟨e, he⟩ x := by
  have hd : 𝒞.domId e = ⟨e, he⟩ := Subtype.ext he
  set m := ℬ.mulId ⟨e, he⟩ (𝒞.ranId x)
  have hm : ℬ.mulId (𝒞.domId e) (𝒞.ranId x) = m := by rw [hd]
  have h1 : ℬ.rAct e m = m.1 := by
    rw [ℬ.rAct_of_isIdentity ⟨e, he⟩ m]
    exact congrArg Subtype.val (by simp only [m, ← ℬ.mulId_assoc, ℬ.mulId_idem])
  have h2 : ℬ.lAct m x = ℬ.lAct ⟨e, he⟩ x := by
    simp only [m, ℬ.lAct_mul, ℬ.lAct_ran_self]
  have hran : 𝒞.ran (ℬ.lAct ⟨e, he⟩ x) = m.1 :=
    (𝒞.ranId_coe _).symm.trans (congrArg Subtype.val (ℬ.ranId_lAct ⟨e, he⟩ x))
  dsimp only [pseudoMul]
  have heq : 𝒞.comp (ℬ.rAct e (ℬ.mulId (𝒞.domId e) (𝒞.ranId x)))
      (ℬ.lAct (ℬ.mulId (𝒞.domId e) (𝒞.ranId x)) x) (ℬ.comp_pseudoMul e x) =
      𝒞.comp (𝒞.ran (ℬ.lAct ⟨e, he⟩ x)) (ℬ.lAct ⟨e, he⟩ x) (𝒞.comp_ran (ℬ.lAct ⟨e, he⟩ x)) := by
    congr 1 <;> simp only [hm, h1, h2, hran]
  exact heq.trans (𝒞.comp_ran_self (ℬ.lAct ⟨e, he⟩ x))

/-- Right action of an identity `e` via the pseudoproduct coincides with `ℬ.rAct x ⟨e, he⟩`. -/
theorem pseudoMul_id_right (x : C) {e : C} (he : 𝒞.IsIdentity e) :
    ℬ.pseudoMul x e = ℬ.rAct x ⟨e, he⟩ := by
  have hr : 𝒞.ranId e = ⟨e, he⟩ := Subtype.ext (𝒞.isIdentity_iff_ran_eq.mp he)
  set m := ℬ.mulId (𝒞.domId x) ⟨e, he⟩
  have hm : ℬ.mulId (𝒞.domId x) (𝒞.ranId e) = m := by rw [hr]
  have h1 : ℬ.rAct x m = ℬ.rAct x ⟨e, he⟩ := by
    simp only [m, ℬ.rAct_mul, ℬ.rAct_dom_self]
  have h2 : ℬ.lAct m e = m.1 := by
    rw [ℬ.lAct_of_isIdentity m ⟨e, he⟩]
    exact congrArg Subtype.val (by simp only [m, ℬ.mulId_assoc, ℬ.mulId_idem])
  have hdom : 𝒞.dom (ℬ.rAct x ⟨e, he⟩) = m.1 :=
    (𝒞.domId_coe _).symm.trans (congrArg Subtype.val (ℬ.domId_rAct x ⟨e, he⟩))
  dsimp only [pseudoMul]
  have heq : 𝒞.comp (ℬ.rAct x (ℬ.mulId (𝒞.domId x) (𝒞.ranId e)))
      (ℬ.lAct (ℬ.mulId (𝒞.domId x) (𝒞.ranId e)) e) (ℬ.comp_pseudoMul x e) =
      𝒞.comp (ℬ.rAct x ⟨e, he⟩) (𝒞.dom (ℬ.rAct x ⟨e, he⟩)) (𝒞.comp_dom (ℬ.rAct x ⟨e, he⟩)) := by
    congr 1 <;> simp only [hm, h1, h2, hdom]
  exact heq.trans (𝒞.comp_self_dom (ℬ.rAct x ⟨e, he⟩))

/-- Right absorption of `𝒞.dom a` under the pseudoproduct. -/
theorem pseudoMul_dom_self (a : C) : ℬ.pseudoMul a (𝒞.dom a) = a := by
  have hr : 𝒞.ranId (𝒞.dom a) = 𝒞.domId a := Subtype.ext (𝒞.ran_dom a)
  have hm : ℬ.mulId (𝒞.domId a) (𝒞.ranId (𝒞.dom a)) = 𝒞.domId a := by
    rw [hr, ℬ.mulId_idem]
  have h1 : ℬ.rAct a (𝒞.domId a) = a := ℬ.rAct_dom_self a
  have h2 : ℬ.lAct (𝒞.domId a) (𝒞.dom a) = 𝒞.dom a := by
    change ℬ.lAct (𝒞.domId a) (𝒞.domId a).1 = (𝒞.domId a).1
    rw [ℬ.lAct_of_isIdentity, ℬ.mulId_idem]
  dsimp only [pseudoMul]
  have heq : 𝒞.comp (ℬ.rAct a (ℬ.mulId (𝒞.domId a) (𝒞.ranId (𝒞.dom a))))
      (ℬ.lAct (ℬ.mulId (𝒞.domId a) (𝒞.ranId (𝒞.dom a))) (𝒞.dom a))
      (ℬ.comp_pseudoMul a (𝒞.dom a)) = 𝒞.comp a (𝒞.dom a) (𝒞.comp_dom a) := by
    congr 1 <;> simp only [hm, h1, h2]
  exact heq.trans (𝒞.comp_self_dom a)

/-- Left absorption of `𝒞.ran a` under the pseudoproduct. -/
theorem pseudoMul_ran_self (a : C) : ℬ.pseudoMul (𝒞.ran a) a = a := by
  have hd : 𝒞.domId (𝒞.ran a) = 𝒞.ranId a := Subtype.ext (𝒞.dom_ran a)
  have hm : ℬ.mulId (𝒞.domId (𝒞.ran a)) (𝒞.ranId a) = 𝒞.ranId a := by
    rw [hd, ℬ.mulId_idem]
  have h1 : ℬ.rAct (𝒞.ran a) (𝒞.ranId a) = 𝒞.ran a := by
    change ℬ.rAct (𝒞.ranId a).1 (𝒞.ranId a) = (𝒞.ranId a).1
    rw [ℬ.rAct_of_isIdentity, ℬ.mulId_idem]
  have h2 : ℬ.lAct (𝒞.ranId a) a = a := ℬ.lAct_ran_self a
  dsimp only [pseudoMul]
  have heq : 𝒞.comp (ℬ.rAct (𝒞.ran a) (ℬ.mulId (𝒞.domId (𝒞.ran a)) (𝒞.ranId a)))
      (ℬ.lAct (ℬ.mulId (𝒞.domId (𝒞.ran a)) (𝒞.ranId a)) a)
      (ℬ.comp_pseudoMul (𝒞.ran a) a) = 𝒞.comp (𝒞.ran a) a (𝒞.comp_ran a) := by
    congr 1 <;> simp only [hm, h1, h2]
  exact heq.trans (𝒞.comp_ran_self a)

/-- Domain identity of a pseudoproduct `ℬ.pseudoMul x y`. -/
theorem domId_pseudoMul (x y : C) :
    𝒞.domId (ℬ.pseudoMul x y) = 𝒞.domId (ℬ.lAct (ℬ.mulId (𝒞.domId x) (𝒞.ranId y)) y) :=
  Subtype.ext (𝒞.dom_comp_val (ℬ.comp_pseudoMul x y))

/-- Range identity of a pseudoproduct `ℬ.pseudoMul x y`. -/
theorem ranId_pseudoMul (x y : C) :
    𝒞.ranId (ℬ.pseudoMul x y) = 𝒞.ranId (ℬ.rAct x (ℬ.mulId (𝒞.domId x) (𝒞.ranId y))) :=
  Subtype.ext (𝒞.ran_comp_val (ℬ.comp_pseudoMul x y))

/-- Associativity of the pseudoproduct `ℬ.pseudoMul`. -/
theorem pseudoMul_assoc (x y z : C) :
    ℬ.pseudoMul (ℬ.pseudoMul x y) z = ℬ.pseudoMul x (ℬ.pseudoMul y z) := by
  set e := ℬ.mulId (𝒞.domId x) (𝒞.ranId y)
  set g := ℬ.mulId (𝒞.domId y) (𝒞.ranId z)
  set m := ℬ.lAct (𝒞.domId x) (ℬ.rAct y (𝒞.ranId z))
  have hm_eq : m = ℬ.rAct (ℬ.lAct e y) (𝒞.ranId z) := by
    dsimp only [m, e]
    rw [ℬ.lAct_mul, ℬ.lAct_ran_self, ← ℬ.lAct_rAct]
  have hm_left : ℬ.rAct (ℬ.lAct e y) (ℬ.mulId (𝒞.domId (ℬ.lAct e y)) (𝒞.ranId z)) = m := by
    rw [ℬ.rAct_mul, ℬ.rAct_dom_self, ← hm_eq]
  have hrg : ℬ.rAct y g = ℬ.rAct y (𝒞.ranId z) := by
    dsimp only [g]
    rw [ℬ.rAct_mul, ℬ.rAct_dom_self]
  have hm_right : ℬ.lAct (ℬ.mulId (𝒞.domId x) (𝒞.ranId (ℬ.rAct y g))) (ℬ.rAct y g) = m := by
    rw [hrg, ℬ.lAct_mul, ℬ.lAct_ran_self]
  have hL_f1 : ℬ.rAct (ℬ.rAct x e)
      (𝒞.ranId (ℬ.rAct (ℬ.lAct e y) (ℬ.mulId (𝒞.domId (ℬ.lAct e y)) (𝒞.ranId z)))) =
      ℬ.rAct x (𝒞.ranId m) := by
    rw [hm_left, ← ℬ.rAct_mul]
    congr 1
    have hre : 𝒞.ranId (ℬ.lAct e y) = e := by
      rw [ℬ.ranId_lAct]
      dsimp only [e]
      rw [ℬ.mulId_assoc, ℬ.mulId_idem]
    have hle := ℬ.ranId_rAct_le (ℬ.lAct e y) (𝒞.ranId z)
    rw [← hm_eq, hre, ℬ.mulId_comm] at hle
    exact hle
  have hdm : 𝒞.domId m = ℬ.mulId (𝒞.domId (ℬ.lAct e y)) (𝒞.ranId z) := by
    rw [hm_eq, ℬ.domId_rAct]
  have hL_f3 : ℬ.lAct (ℬ.mulId (𝒞.domId (ℬ.lAct e y)) (𝒞.ranId z)) z = ℬ.lAct (𝒞.domId m) z := by
    rw [hdm]
  have hR_f1 : ℬ.rAct x (ℬ.mulId (𝒞.domId x) (𝒞.ranId (ℬ.rAct y g))) = ℬ.rAct x (𝒞.ranId m) := by
    rw [← hm_right, ℬ.ranId_lAct, ℬ.mulId_assoc, ℬ.mulId_idem]
  have hR_f3 : ℬ.lAct (𝒞.domId (ℬ.lAct (ℬ.mulId (𝒞.domId x) (𝒞.ranId (ℬ.rAct y g)))
      (ℬ.rAct y g))) (ℬ.lAct g z) = ℬ.lAct (𝒞.domId m) z := by
    rw [hm_right, ← ℬ.lAct_mul]
    congr 1
    have hdg : 𝒞.domId (ℬ.rAct y g) = g := by
      rw [ℬ.domId_rAct]
      dsimp only [g]
      rw [← ℬ.mulId_assoc, ℬ.mulId_idem]
    have hle := ℬ.domId_lAct_le (ℬ.mulId (𝒞.domId x) (𝒞.ranId (ℬ.rAct y g))) (ℬ.rAct y g)
    rw [hm_right, hdg] at hle
    exact hle
  have hrm_id : ℬ.mulId (𝒞.domId x) (𝒞.ranId m) = 𝒞.ranId m := by
    dsimp only [m]
    rw [ℬ.ranId_lAct, ← ℬ.mulId_assoc, ℬ.mulId_idem]
  have hdm_id : ℬ.mulId (𝒞.domId m) (𝒞.ranId z) = 𝒞.domId m := by
    rw [hdm, ℬ.mulId_assoc, ℬ.mulId_idem]
  have hc1 : 𝒞.Comp (ℬ.rAct x (𝒞.ranId m)) m := by
    rw [𝒞.comp_iff_dom_eq_ran]
    have hd : 𝒞.domId (ℬ.rAct x (𝒞.ranId m)) = 𝒞.ranId m := by
      rw [ℬ.domId_rAct, hrm_id]
    exact congrArg Subtype.val hd
  have hc2 : 𝒞.Comp m (ℬ.lAct (𝒞.domId m) z) := by
    rw [𝒞.comp_iff_dom_eq_ran]
    have hr : 𝒞.ranId (ℬ.lAct (𝒞.domId m) z) = 𝒞.domId m := by
      rw [ℬ.ranId_lAct, hdm_id]
    exact (congrArg Subtype.val hr).symm
  have hL : ℬ.pseudoMul (ℬ.pseudoMul x y) z =
      𝒞.comp (𝒞.comp (ℬ.rAct x (𝒞.ranId m)) m hc1) (ℬ.lAct (𝒞.domId m) z)
        (𝒞.comp_left_comp hc1 hc2) := by
    have hdf : 𝒞.domId (ℬ.pseudoMul x y) = 𝒞.domId (ℬ.lAct e y) := ℬ.domId_pseudoMul x y
    conv_lhs => dsimp only [pseudoMul]
    calc 𝒞.comp (ℬ.rAct (ℬ.pseudoMul x y) (ℬ.mulId (𝒞.domId (ℬ.pseudoMul x y)) (𝒞.ranId z)))
            (ℬ.lAct (ℬ.mulId (𝒞.domId (ℬ.pseudoMul x y)) (𝒞.ranId z)) z)
            (ℬ.comp_pseudoMul (ℬ.pseudoMul x y) z)
        = 𝒞.comp (ℬ.rAct (𝒞.comp (ℬ.rAct x e) (ℬ.lAct e y) (ℬ.comp_pseudoMul x y))
              (ℬ.mulId (𝒞.domId (ℬ.lAct e y)) (𝒞.ranId z)))
            (ℬ.lAct (ℬ.mulId (𝒞.domId (ℬ.lAct e y)) (𝒞.ranId z)) z)
            (by rw [← hdf]; exact ℬ.comp_pseudoMul (ℬ.pseudoMul x y) z) :=
          comp_congr (by rw [hdf]; rfl) (by rw [hdf])
      _ = 𝒞.comp (𝒞.comp (ℬ.rAct (ℬ.rAct x e)
              (𝒞.ranId (ℬ.rAct (ℬ.lAct e y) (ℬ.mulId (𝒞.domId (ℬ.lAct e y)) (𝒞.ranId z)))))
            (ℬ.rAct (ℬ.lAct e y) (ℬ.mulId (𝒞.domId (ℬ.lAct e y)) (𝒞.ranId z)))
            (ℬ.comp_rAct (ℬ.comp_pseudoMul x y) (ℬ.mulId (𝒞.domId (ℬ.lAct e y)) (𝒞.ranId z))))
            (ℬ.lAct (ℬ.mulId (𝒞.domId (ℬ.lAct e y)) (𝒞.ranId z)) z)
            (𝒞.comp_left_comp
              (ℬ.comp_rAct (ℬ.comp_pseudoMul x y) (ℬ.mulId (𝒞.domId (ℬ.lAct e y)) (𝒞.ranId z)))
              (by rw [hm_left, ← hdm]; exact hc2)) :=
          comp_congr (ℬ.rAct_comp (ℬ.comp_pseudoMul x y) _) rfl
      _ = 𝒞.comp (𝒞.comp (ℬ.rAct x (𝒞.ranId m)) m hc1) (ℬ.lAct (𝒞.domId m) z)
            (𝒞.comp_left_comp hc1 hc2) :=
          comp_congr (comp_congr hL_f1 hm_left) hL_f3
  have hR : ℬ.pseudoMul x (ℬ.pseudoMul y z) =
      𝒞.comp (ℬ.rAct x (𝒞.ranId m))
        (𝒞.comp m (ℬ.lAct (𝒞.domId m) z) hc2)
        (𝒞.comp_right_comp hc1 hc2) := by
    have hrg' : 𝒞.ranId (ℬ.pseudoMul y z) = 𝒞.ranId (ℬ.rAct y g) := ℬ.ranId_pseudoMul y z
    conv_lhs => dsimp only [pseudoMul]
    calc 𝒞.comp (ℬ.rAct x (ℬ.mulId (𝒞.domId x) (𝒞.ranId (ℬ.pseudoMul y z))))
            (ℬ.lAct (ℬ.mulId (𝒞.domId x) (𝒞.ranId (ℬ.pseudoMul y z))) (ℬ.pseudoMul y z))
            (ℬ.comp_pseudoMul x (ℬ.pseudoMul y z))
        = 𝒞.comp (ℬ.rAct x (ℬ.mulId (𝒞.domId x) (𝒞.ranId (ℬ.rAct y g))))
            (ℬ.lAct (ℬ.mulId (𝒞.domId x) (𝒞.ranId (ℬ.rAct y g)))
              (𝒞.comp (ℬ.rAct y g) (ℬ.lAct g z) (ℬ.comp_pseudoMul y z)))
            (by rw [← hrg']; exact ℬ.comp_pseudoMul x (ℬ.pseudoMul y z)) :=
          comp_congr (by rw [hrg']) (by rw [hrg']; rfl)
      _ = 𝒞.comp (ℬ.rAct x (ℬ.mulId (𝒞.domId x) (𝒞.ranId (ℬ.rAct y g))))
            (𝒞.comp (ℬ.lAct (ℬ.mulId (𝒞.domId x) (𝒞.ranId (ℬ.rAct y g))) (ℬ.rAct y g))
              (ℬ.lAct (𝒞.domId (ℬ.lAct (ℬ.mulId (𝒞.domId x) (𝒞.ranId (ℬ.rAct y g)))
                (ℬ.rAct y g))) (ℬ.lAct g z))
              (ℬ.comp_lAct (ℬ.mulId (𝒞.domId x) (𝒞.ranId (ℬ.rAct y g)))
                (ℬ.comp_pseudoMul y z)))
            (𝒞.comp_right_comp
              (by
                change 𝒞.Comp (ℬ.rAct x (ℬ.mulId (𝒞.domId x) (𝒞.ranId (ℬ.rAct y g))))
                  (ℬ.lAct (ℬ.mulId (𝒞.domId x) (𝒞.ranId (ℬ.rAct y g))) (ℬ.rAct y g))
                rw [hm_right, hR_f1]
                exact hc1)
              (ℬ.comp_lAct (ℬ.mulId (𝒞.domId x) (𝒞.ranId (ℬ.rAct y g)))
                (ℬ.comp_pseudoMul y z))) :=
          comp_congr rfl (ℬ.lAct_comp _ (ℬ.comp_pseudoMul y z))
      _ = 𝒞.comp (ℬ.rAct x (𝒞.ranId m))
            (𝒞.comp m (ℬ.lAct (𝒞.domId m) z) hc2)
            (𝒞.comp_right_comp hc1 hc2) :=
          comp_congr hR_f1 (comp_congr hm_right hR_f3)
  rw [hL, hR, 𝒞.comp_assoc]

/-- The `Semigroup C` structure on `C` induced by the pseudoproduct `ℬ.pseudoMul`. -/
@[expose, instance_reducible] def toSemigroup : Semigroup C :=
  { mul := ℬ.pseudoMul, mul_assoc := ℬ.pseudoMul_assoc }

/-- The `EhresmannSemigroup C` reconstructed from an `EhresmannBiaction 𝒞` via the
pseudoproduct `ℬ.pseudoMul` (Lawson 1991, J. Algebra **141**, 422–462). -/
@[expose, instance_reducible] def toEhresmannSemigroup :
    @EhresmannSemigroup C ℬ.toSemigroup :=
  let _ := ℬ.toSemigroup
  EhresmannSemigroup.ofSubset 𝒞.identities 𝒞.domId 𝒞.ranId
    (fun _ _ he hf ↦ by
      change ℬ.pseudoMul _ _ ∈ 𝒞.identities
      rw [ℬ.pseudoMul_id_eq he hf]
      exact (ℬ.mulId ⟨_, he⟩ ⟨_, hf⟩).2)
    (fun _ _ he hf ↦ by
      change ℬ.pseudoMul _ _ = ℬ.pseudoMul _ _
      rw [ℬ.pseudoMul_id_eq he hf, ℬ.pseudoMul_id_eq hf he, ℬ.mulId_comm])
    (fun _ he ↦ he)
    (fun _ he ↦ 𝒞.isIdentity_iff_ran_eq.mp he)
    ℬ.pseudoMul_dom_self
    ℬ.pseudoMul_ran_self
    (fun a b ↦ by
      have hd : 𝒞.domId (𝒞.dom a) = 𝒞.domId a := Subtype.ext (𝒞.dom_dom a)
      change 𝒞.domId (ℬ.pseudoMul (𝒞.dom a) b) = 𝒞.domId (ℬ.pseudoMul a b)
      rw [ℬ.domId_pseudoMul, ℬ.domId_pseudoMul, hd])
    (fun a b ↦ by
      have hr : 𝒞.ranId (𝒞.ran b) = 𝒞.ranId b := Subtype.ext (𝒞.ran_ran b)
      change 𝒞.ranId (ℬ.pseudoMul a (𝒞.ran b)) = 𝒞.ranId (ℬ.pseudoMul a b)
      rw [ℬ.ranId_pseudoMul, ℬ.ranId_pseudoMul, hr])

/-- Multiplication in `ℬ.toSemigroup` is `ℬ.pseudoMul`. -/
theorem mul_toEhresmannSemigroup (x y : C) :
    @HMul.hMul C C C (@instHMul C ℬ.toSemigroup.toMul) x y = ℬ.pseudoMul x y := rfl

/-- `starOp` in `ℬ.toEhresmannSemigroup` is `𝒞.dom`. -/
theorem starOp_toEhresmannSemigroup (a : C) :
    @EhresmannSemigroup.starOp C ℬ.toSemigroup ℬ.toEhresmannSemigroup a = 𝒞.dom a := rfl

/-- `plusOp` in `ℬ.toEhresmannSemigroup` is `𝒞.ran`. -/
theorem plusOp_toEhresmannSemigroup (a : C) :
    @EhresmannSemigroup.plusOp C ℬ.toSemigroup ℬ.toEhresmannSemigroup a = 𝒞.ran a := rfl

/-- The projections of `ℬ.toEhresmannSemigroup` coincide with `𝒞.identities`. -/
theorem projections_toEhresmannSemigroup :
    @EhresmannSemigroup.projections C ℬ.toSemigroup ℬ.toEhresmannSemigroup = 𝒞.identities := by
  let _ := ℬ.toSemigroup
  rw [toEhresmannSemigroup]
  exact EhresmannSemigroup.projections_ofSubset _ _ _ _ _ _ _ _ _ _ _

/-- Applying `EhresmannSemigroup.toPartialCategory` to `ℬ.toEhresmannSemigroup` recovers `𝒞`. -/
theorem toEhresmannSemigroup_toPartialCategory :
    @EhresmannSemigroup.toPartialCategory C ℬ.toSemigroup ℬ.toEhresmannSemigroup = 𝒞 := by
  let _ := ℬ.toSemigroup
  let _ := ℬ.toEhresmannSemigroup
  refine _root_.CategoryTheory.PartialCategory.ext
    (funext fun a ↦ funext fun b ↦ ?_) (funext fun a ↦ ?_) (funext fun a ↦ ?_)
  · by_cases hab : 𝒞.dom a = 𝒞.ran b
    · have hc : 𝒞.Comp a b := 𝒞.comp_iff_dom_eq_ran.mpr hab
      have hsp : EhresmannSemigroup.starOp a = EhresmannSemigroup.plusOp b := hab
      rw [EhresmannSemigroup.toPartialCategory_comp?_of_eq hsp, 𝒞.comp?_eq_some hc]
      refine congrArg some ?_
      change ℬ.pseudoMul a b = 𝒞.comp a b hc
      have hm : ℬ.mulId (𝒞.domId a) (𝒞.ranId b) = 𝒞.domId a := by
        rw [show 𝒞.ranId b = 𝒞.domId a from Subtype.ext hab.symm, ℬ.mulId_idem]
      have h1 : ℬ.rAct a (𝒞.domId a) = a := ℬ.rAct_dom_self a
      have h2 : ℬ.lAct (𝒞.domId a) b = b := by
        rw [show 𝒞.domId a = 𝒞.ranId b from Subtype.ext hab]
        exact ℬ.lAct_ran_self b
      dsimp only [pseudoMul]
      congr 1 <;> simp only [hm, h1, h2]
    · have hsp : EhresmannSemigroup.starOp a ≠ EhresmannSemigroup.plusOp b := hab
      rw [EhresmannSemigroup.toPartialCategory_comp?_of_ne hsp,
        𝒞.comp?_eq_none_iff.mpr (fun hc ↦ hab (𝒞.comp_iff_dom_eq_ran.mp hc))]
  · exact EhresmannSemigroup.toPartialCategory_dom a
  · exact EhresmannSemigroup.toPartialCategory_ran a

end Pseudoproduct

private lemma heq_of_fields {C : Type u}
    {𝒞₁ 𝒞₂ : _root_.CategoryTheory.PartialCategory C} (h𝒞 : 𝒞₁ = 𝒞₂)
    {ℬ₁ : EhresmannBiaction 𝒞₁} {ℬ₂ : EhresmannBiaction 𝒞₂}
    (hmulId : ∀ (e₁ : 𝒞₁.Identities) (e₂ : 𝒞₂.Identities)
      (f₁ : 𝒞₁.Identities) (f₂ : 𝒞₂.Identities),
      e₁.1 = e₂.1 → f₁.1 = f₂.1 → (ℬ₁.mulId e₁ f₁).1 = (ℬ₂.mulId e₂ f₂).1)
    (hlAct : ∀ (e₁ : 𝒞₁.Identities) (e₂ : 𝒞₂.Identities) (a : C),
      e₁.1 = e₂.1 → ℬ₁.lAct e₁ a = ℬ₂.lAct e₂ a)
    (hrAct : ∀ (a : C) (e₁ : 𝒞₁.Identities) (e₂ : 𝒞₂.Identities),
      e₁.1 = e₂.1 → ℬ₁.rAct a e₁ = ℬ₂.rAct a e₂) : HEq ℬ₁ ℬ₂ := by
  subst h𝒞
  have hm : ℬ₁.mulId = ℬ₂.mulId := funext fun e ↦ funext fun f ↦
    Subtype.ext (hmulId e e f f rfl rfl)
  have hl : ℬ₁.lAct = ℬ₂.lAct := funext fun e ↦ funext fun a ↦ hlAct e e a rfl
  have hr : ℬ₁.rAct = ℬ₂.rAct := funext fun a ↦ funext fun e ↦ hrAct a e e rfl
  cases ℬ₁; cases ℬ₂
  simp only at hm hl hr
  subst hm hl hr
  rfl

/-- The canonical biaction of the pseudoproduct Ehresmann semigroup of `ℬ`
recovers `ℬ` up to `HEq` (over `toEhresmannSemigroup_toPartialCategory`). -/
theorem toEhresmannSemigroup_toEhresmannBiaction {C : Type u}
    {𝒞 : _root_.CategoryTheory.PartialCategory C} (ℬ : EhresmannBiaction 𝒞) :
    HEq (@EhresmannSemigroup.toEhresmannBiaction C ℬ.toSemigroup ℬ.toEhresmannSemigroup) ℬ := by
  let _ := ℬ.toSemigroup
  let _ := ℬ.toEhresmannSemigroup
  refine heq_of_fields ℬ.toEhresmannSemigroup_toPartialCategory ?_ ?_ ?_
  · intro e₁ e₂ f₁ f₂ he hf
    change ((EhresmannSemigroup.toEhresmannBiaction C).mulId e₁ f₁).1 = (ℬ.mulId e₂ f₂).1
    rw [EhresmannSemigroup.toEhresmannBiaction_mulId_coe, ℬ.mul_toEhresmannSemigroup, he, hf]
    exact ℬ.pseudoMul_id_eq e₂.2 f₂.2
  · intro e₁ e₂ a he
    change (EhresmannSemigroup.toEhresmannBiaction C).lAct e₁ a = ℬ.lAct e₂ a
    rw [EhresmannSemigroup.toEhresmannBiaction_lAct, ℬ.mul_toEhresmannSemigroup, he]
    exact ℬ.pseudoMul_id_left e₂.2 a
  · intro a e₁ e₂ he
    change (EhresmannSemigroup.toEhresmannBiaction C).rAct a e₁ = ℬ.rAct a e₂
    rw [EhresmannSemigroup.toEhresmannBiaction_rAct, ℬ.mul_toEhresmannSemigroup, he]
    exact ℬ.pseudoMul_id_right a e₂.2

end EhresmannBiaction
end CategoryTheory

namespace EhresmannSemigroup

private lemma heq_ehresmannSemigroup {S : Type u} {s₁ s₂ : Semigroup S} (hs : s₁ = s₂)
    {E₁ : @EhresmannSemigroup S s₁} {E₂ : @EhresmannSemigroup S s₂}
    (hstar : E₁.starOp = E₂.starOp) (hplus : E₁.plusOp = E₂.plusOp) : HEq E₁ E₂ := by
  subst hs
  exact heq_of_eq (EhresmannSemigroup.ext hstar hplus)

/-- Reconstructing a `Semigroup` from `toEhresmannBiaction S` recovers the original semigroup
structure on `S`. -/
theorem toEhresmannBiaction_toSemigroup (S : Type u) [Semigroup S] [EhresmannSemigroup S] :
    (toEhresmannBiaction S).toSemigroup = ‹Semigroup S› := by
  refine Semigroup.ext (funext fun a ↦ funext fun b ↦ ?_)
  have hd : ((toPartialCategory S).domId a).1 = starOp a :=
    (_root_.CategoryTheory.PartialCategory.domId_coe _ a).trans (toPartialCategory_dom a)
  have hr : ((toPartialCategory S).ranId b).1 = plusOp b :=
    (_root_.CategoryTheory.PartialCategory.ranId_coe _ b).trans (toPartialCategory_ran b)
  change (toEhresmannBiaction S).pseudoMul a b = a * b
  dsimp only [CategoryTheory.EhresmannBiaction.pseudoMul]
  simp only [toEhresmannBiaction_rAct, toEhresmannBiaction_lAct, toEhresmannBiaction_mulId_coe,
    hd, hr]
  exact (mul_eq_restricted_comp a b).symm

/-- Reconstructing an `EhresmannSemigroup` from `toEhresmannBiaction S` recovers the original
Ehresmann semigroup structure on `S` up to heterogeneous equality over
`toEhresmannBiaction_toSemigroup`. -/
theorem toEhresmannBiaction_toEhresmannSemigroup (S : Type u) [Semigroup S]
    [EhresmannSemigroup S] :
    HEq (toEhresmannBiaction S).toEhresmannSemigroup ‹EhresmannSemigroup S› :=
  heq_ehresmannSemigroup (toEhresmannBiaction_toSemigroup S)
    (funext fun a ↦
      ((toEhresmannBiaction S).starOp_toEhresmannSemigroup a).trans (toPartialCategory_dom a))
    (funext fun a ↦
      ((toEhresmannBiaction S).plusOp_toEhresmannSemigroup a).trans (toPartialCategory_ran a))

end EhresmannSemigroup

/-! ### 6. Concrete `[Nontrivial]` Witnesses on `Semigroup.BicyclicMonoid` -/

namespace EhresmannSemigroup

/-- Canonical `EhresmannBiaction` on the restricted partial category of the `[Nontrivial]`
bicyclic monoid `Semigroup.BicyclicMonoid`. -/
@[expose] noncomputable def bicyclicEhresmannBiaction :
    @CategoryTheory.EhresmannBiaction _root_.Semigroup.BicyclicMonoid
      (@toPartialCategory _root_.Semigroup.BicyclicMonoid _
        bicyclicEhresmannMonoid.toEhresmannSemigroup) :=
  @toEhresmannBiaction _root_.Semigroup.BicyclicMonoid _
    bicyclicEhresmannMonoid.toEhresmannSemigroup

/-- In the restricted partial category of `Semigroup.BicyclicMonoid`, `p` is not composable with
itself because `starOp p = idem 1 ≠ idem 0 = plusOp p`. -/
theorem bicyclic_not_comp_p_p :
    ¬ (@toPartialCategory _root_.Semigroup.BicyclicMonoid _
      bicyclicEhresmannMonoid.toEhresmannSemigroup).Comp
      _root_.Semigroup.BicyclicMonoid.p _root_.Semigroup.BicyclicMonoid.p := by
  let _ := bicyclicEhresmannMonoid.toEhresmannSemigroup
  rw [toPartialCategory_comp_iff, bicyclic_starOp, bicyclic_plusOp]
  intro h
  have h0 := congrArg _root_.Semigroup.BicyclicMonoid.left h
  simp at h0

/-- Nontrivial left action witness in `bicyclicEhresmannBiaction`: acting on `p` by `idem 1`
produces `⟨1, 2⟩ ≠ p`. -/
theorem bicyclic_lAct_idem_one_p :
    let _ := bicyclicEhresmannMonoid.toEhresmannSemigroup
    let e : (@toPartialCategory _root_.Semigroup.BicyclicMonoid _
        bicyclicEhresmannMonoid.toEhresmannSemigroup).Identities :=
      ⟨_root_.Semigroup.BicyclicMonoid.idem 1,
        toPartialCategory_isIdentity_iff.mpr
          (mem_projections_iff.mpr (by rw [bicyclic_starOp]; rfl))⟩
    bicyclicEhresmannBiaction.lAct e _root_.Semigroup.BicyclicMonoid.p = ⟨1, 2⟩ ∧
      bicyclicEhresmannBiaction.lAct e _root_.Semigroup.BicyclicMonoid.p ≠
        _root_.Semigroup.BicyclicMonoid.p := by
  let _ := bicyclicEhresmannMonoid.toEhresmannSemigroup
  let e : (@toPartialCategory _root_.Semigroup.BicyclicMonoid _
      bicyclicEhresmannMonoid.toEhresmannSemigroup).Identities :=
    ⟨_root_.Semigroup.BicyclicMonoid.idem 1,
      toPartialCategory_isIdentity_iff.mpr
        (mem_projections_iff.mpr (by rw [bicyclic_starOp]; rfl))⟩
  have hval : bicyclicEhresmannBiaction.lAct e _root_.Semigroup.BicyclicMonoid.p = ⟨1, 2⟩ := by
    rw [show bicyclicEhresmannBiaction.lAct e _root_.Semigroup.BicyclicMonoid.p =
      _root_.Semigroup.BicyclicMonoid.idem 1 * _root_.Semigroup.BicyclicMonoid.p from
      toEhresmannBiaction_lAct e _root_.Semigroup.BicyclicMonoid.p]
    ext <;> simp
  refine ⟨hval, fun h ↦ ?_⟩
  rw [hval] at h
  have h0 := congrArg _root_.Semigroup.BicyclicMonoid.left h
  simp at h0

/-- The reconstructed Ehresmann semigroup `bicyclicEhresmannBiaction.toEhresmannSemigroup` on the
`[Nontrivial]` carrier `Semigroup.BicyclicMonoid` is non-commutative. -/
theorem bicyclic_pseudoMul_not_comm :
    bicyclicEhresmannBiaction.pseudoMul
        _root_.Semigroup.BicyclicMonoid.p _root_.Semigroup.BicyclicMonoid.q ≠
      bicyclicEhresmannBiaction.pseudoMul
        _root_.Semigroup.BicyclicMonoid.q _root_.Semigroup.BicyclicMonoid.p := by
  let _ := bicyclicEhresmannMonoid.toEhresmannSemigroup
  have hpq : bicyclicEhresmannBiaction.pseudoMul
      _root_.Semigroup.BicyclicMonoid.p _root_.Semigroup.BicyclicMonoid.q =
      _root_.Semigroup.BicyclicMonoid.p * _root_.Semigroup.BicyclicMonoid.q := by
    have hd :=
      (_root_.CategoryTheory.PartialCategory.domId_coe _ _root_.Semigroup.BicyclicMonoid.p).trans
        (toPartialCategory_dom _root_.Semigroup.BicyclicMonoid.p)
    have hr :=
      (_root_.CategoryTheory.PartialCategory.ranId_coe _ _root_.Semigroup.BicyclicMonoid.q).trans
        (toPartialCategory_ran _root_.Semigroup.BicyclicMonoid.q)
    dsimp only [CategoryTheory.EhresmannBiaction.pseudoMul, bicyclicEhresmannBiaction]
    simp only [toEhresmannBiaction_rAct, toEhresmannBiaction_lAct, toEhresmannBiaction_mulId_coe,
      hd, hr]
    exact (mul_eq_restricted_comp
      _root_.Semigroup.BicyclicMonoid.p _root_.Semigroup.BicyclicMonoid.q).symm
  have hqp : bicyclicEhresmannBiaction.pseudoMul
      _root_.Semigroup.BicyclicMonoid.q _root_.Semigroup.BicyclicMonoid.p =
      _root_.Semigroup.BicyclicMonoid.q * _root_.Semigroup.BicyclicMonoid.p := by
    have hd :=
      (_root_.CategoryTheory.PartialCategory.domId_coe _ _root_.Semigroup.BicyclicMonoid.q).trans
        (toPartialCategory_dom _root_.Semigroup.BicyclicMonoid.q)
    have hr :=
      (_root_.CategoryTheory.PartialCategory.ranId_coe _ _root_.Semigroup.BicyclicMonoid.p).trans
        (toPartialCategory_ran _root_.Semigroup.BicyclicMonoid.p)
    dsimp only [CategoryTheory.EhresmannBiaction.pseudoMul, bicyclicEhresmannBiaction]
    simp only [toEhresmannBiaction_rAct, toEhresmannBiaction_lAct, toEhresmannBiaction_mulId_coe,
      hd, hr]
    exact (mul_eq_restricted_comp
      _root_.Semigroup.BicyclicMonoid.q _root_.Semigroup.BicyclicMonoid.p).symm
  rw [hpq, hqp]
  exact _root_.Semigroup.BicyclicMonoid.not_comm

end EhresmannSemigroup

namespace InverseSemigroup

/-- In `toPartialGroupoid Semigroup.BicyclicMonoid`, `p` is not composable with itself. -/
theorem bicyclic_toPartialGroupoid_not_comp_p_p :
    ¬ (toPartialGroupoid _root_.Semigroup.BicyclicMonoid).Comp
      _root_.Semigroup.BicyclicMonoid.p _root_.Semigroup.BicyclicMonoid.p := by
  rw [toPartialGroupoid_comp_iff, _root_.Semigroup.BicyclicMonoid.star_mul_self,
    _root_.Semigroup.BicyclicMonoid.mul_star_self]
  intro h
  have h0 := congrArg _root_.Semigroup.BicyclicMonoid.left h
  simp at h0

/-- In `toPartialGroupoid Semigroup.BicyclicMonoid`, the partial inverse of `p` is `q`. -/
theorem bicyclic_toPartialGroupoid_inv_p :
    (toPartialGroupoid _root_.Semigroup.BicyclicMonoid).inv _root_.Semigroup.BicyclicMonoid.p =
      _root_.Semigroup.BicyclicMonoid.q := by
  rw [toPartialGroupoid_inv]; rfl

end InverseSemigroup

end PaperLib
