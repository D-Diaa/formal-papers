module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Commutative Hopf Algebroids, Corepresented Groupoids, and Quotient Hopf Algebroids

Commutative Hopf algebroids `(A, Γ, T)` corepresenting groupoids of commutative rings, invariant
ideals, and quotient commutative Hopf algebroids:
1. `CommHopfAlgebroid` and pushout universal lift API (`desc`, `descEquiv`, `ringHom_ext`,
   `coassoc_desc`).
2. Corepresented groupoids (`CorepObj`, `CorepHom`, `instGroupoidCorepObj`) and covariant
   functoriality (`mapCorepFunctor`).
3. Invariant ideals (`IsInvariantIdeal`, kernel invariance characterization, lattice and product
   closure, conjugation and counit laws) and quotient Hopf algebroids (`quotientPushoutIdeal`,
   `map_coproduct_le_quotientPushoutIdeal`, `quotient`).

## Main declarations

- `CommHopfAlgebroid`, `CommHopfAlgebroid.desc`, `CommHopfAlgebroid.descEquiv`,
  `CommHopfAlgebroid.ringHom_ext`, `CommHopfAlgebroid.coassoc_desc`, `CommHopfAlgebroid.CorepObj`,
  `CommHopfAlgebroid.CorepHom`, `CommHopfAlgebroid.instGroupoidCorepObj`,
  `CommHopfAlgebroid.mapCorepFunctor`.
- `CommHopfAlgebroid.IsInvariantIdeal`, `CommHopfAlgebroid.isInvariantIdeal_iff`,
  `CommHopfAlgebroid.isInvariantIdeal_iff_ker`, `CommHopfAlgebroid.IsInvariantIdeal.bot`,
  `CommHopfAlgebroid.IsInvariantIdeal.top`, `CommHopfAlgebroid.IsInvariantIdeal.sup`,
  `CommHopfAlgebroid.IsInvariantIdeal.iSup`, `CommHopfAlgebroid.IsInvariantIdeal.mul`,
  `CommHopfAlgebroid.IsInvariantIdeal.map_conjugation`,
  `CommHopfAlgebroid.IsInvariantIdeal.map_counit`, `CommHopfAlgebroid.quotientPushoutIdeal`,
  `CommHopfAlgebroid.map_coproduct_le_quotientPushoutIdeal`, `CommHopfAlgebroid.quotient`,
  `CommHopfAlgebroid.pairGroupoid`, `CommHopfAlgebroid.not_isInvariantIdeal_pairGroupoid_ker_fst`.
-/

public section
open CategoryTheory Limits
universe u

/-- A **commutative Hopf algebroid** `(A, Γ, T)` over commutative rings `A`, `Γ`, and pushout ring
`T` consists of units `η_L, η_R : A →+* Γ`, counit `ε : Γ →+* A`, conjugation `c : Γ →+* Γ`,
pushout factors `ι₁, ι₂ : Γ →+* T` forming a pushout in `CommRingCat` over `(η_R, η_L)`, and a
coproduct `Δ : Γ →+* T` satisfying the cogroupoid axioms. -/
structure CommHopfAlgebroid (A Γ T : Type u) [CommRing A] [CommRing Γ] [CommRing T] where
  /-- Left unit `η_L : A →+* Γ` classifying source objects. -/
  leftUnit : A →+* Γ
  /-- Right unit `η_R : A →+* Γ` classifying target objects. -/
  rightUnit : A →+* Γ
  /-- Counit `ε : Γ →+* A` classifying identity morphisms. -/
  counit : Γ →+* A
  /-- Conjugation `c : Γ →+* Γ` classifying inverse morphisms. -/
  conjugation : Γ →+* Γ
  /-- First pushout factor `ι₁ : Γ →+* T`. -/
  inl : Γ →+* T
  /-- Second pushout factor `ι₂ : Γ →+* T`. -/
  inr : Γ →+* T
  /-- Coproduct `Δ : Γ →+* T` classifying morphism composition. -/
  coproduct : Γ →+* T
  /-- Categorical pushout witness for `(T, ι₁, ι₂)` over `(η_R, η_L)` in `CommRingCat`. -/
  isPushout : IsPushout (CommRingCat.ofHom rightUnit) (CommRingCat.ofHom leftUnit)
    (CommRingCat.ofHom inl) (CommRingCat.ofHom inr)
  /-- Left counit retraction `ε ∘ η_L = id_A`. -/
  counit_comp_leftUnit : counit.comp leftUnit = RingHom.id A
  /-- Right counit retraction `ε ∘ η_R = id_A`. -/
  counit_comp_rightUnit : counit.comp rightUnit = RingHom.id A
  /-- Left unit compatibility `Δ ∘ η_L = ι₁ ∘ η_L`. -/
  coproduct_comp_leftUnit : coproduct.comp leftUnit = inl.comp leftUnit
  /-- Right unit compatibility `Δ ∘ η_R = ι₂ ∘ η_R`. -/
  coproduct_comp_rightUnit : coproduct.comp rightUnit = inr.comp rightUnit
  /-- Left counit law `⟨η_L ∘ ε, id_Γ⟩ ∘ Δ = id_Γ`. -/
  left_counit_coproduct : ∀ (h : T →+* Γ),
    h.comp inl = leftUnit.comp counit → h.comp inr = RingHom.id Γ → h.comp coproduct = RingHom.id Γ
  /-- Right counit law `⟨id_Γ, η_R ∘ ε⟩ ∘ Δ = id_Γ`. -/
  right_counit_coproduct : ∀ (h : T →+* Γ),
    h.comp inl = RingHom.id Γ → h.comp inr = rightUnit.comp counit → h.comp coproduct = RingHom.id Γ
  /-- Conjugation swaps `η_L` to `η_R`. -/
  conjugation_comp_leftUnit : conjugation.comp leftUnit = rightUnit
  /-- Conjugation swaps `η_R` to `η_L`. -/
  conjugation_comp_rightUnit : conjugation.comp rightUnit = leftUnit
  /-- Conjugation is involutive: `c ∘ c = id_Γ`. -/
  conjugation_comp_conjugation : conjugation.comp conjugation = RingHom.id Γ
  /-- Counit invariance `ε ∘ c = ε`. -/
  counit_comp_conjugation : counit.comp conjugation = counit
  /-- Left antipode law `⟨c, id_Γ⟩ ∘ Δ = η_R ∘ ε`. -/
  left_conjugation_coproduct : ∀ (h : T →+* Γ),
    h.comp inl = conjugation → h.comp inr = RingHom.id Γ → h.comp coproduct = rightUnit.comp counit
  /-- Right antipode law `⟨id_Γ, c⟩ ∘ Δ = η_L ∘ ε`. -/
  right_conjugation_coproduct : ∀ (h : T →+* Γ),
    h.comp inl = RingHom.id Γ → h.comp inr = conjugation → h.comp coproduct = leftUnit.comp counit
  /-- Coassociativity on composable triples `γ₁, γ₂, γ₃ : Γ →+* R`. -/
  coassoc : ∀ {R : Type u} [CommRing R] (γ₁ γ₂ γ₃ : Γ →+* R) (h₁₂ h₂₃ h₁₂_₃ h₁_₂₃ : T →+* R),
    h₁₂.comp inl = γ₁ → h₁₂.comp inr = γ₂ → h₂₃.comp inl = γ₂ → h₂₃.comp inr = γ₃ →
    h₁₂_₃.comp inl = h₁₂.comp coproduct → h₁₂_₃.comp inr = γ₃ →
    h₁_₂₃.comp inl = γ₁ → h₁_₂₃.comp inr = h₂₃.comp coproduct →
    h₁₂_₃.comp coproduct = h₁_₂₃.comp coproduct

namespace CommHopfAlgebroid
section BasicAPI
variable {A Γ T : Type u} [CommRing A] [CommRing Γ] [CommRing T] (H : CommHopfAlgebroid A Γ T)

/-- Pushout square witness `IsPushout` in `CommRingCat` constructed from existence and uniqueness of
ring homomorphism lifts. -/
theorem isPushout_of_existsUnique {f₁ f₂ : A →+* Γ} {i₁ i₂ : Γ →+* T} (hw : i₁.comp f₁ = i₂.comp f₂)
    (hdesc : ∀ {R : Type u} [CommRing R] (g₁ g₂ : Γ →+* R),
      g₁.comp f₁ = g₂.comp f₂ → ∃! h : T →+* R, h.comp i₁ = g₁ ∧ h.comp i₂ = g₂) :
    IsPushout (CommRingCat.ofHom f₁) (CommRingCat.ofHom f₂)
      (CommRingCat.ofHom i₁) (CommRingCat.ofHom i₂) :=
  IsPushout.of_isColimit <| Limits.PushoutCocone.isColimitAux'
    (Limits.PushoutCocone.mk (CommRingCat.ofHom i₁) (CommRingCat.ofHom i₂)
      (by simp [← CommRingCat.ofHom_comp, hw])) fun s ↦ by
      have hs : s.inl.hom.comp f₁ = s.inr.hom.comp f₂ := by
        simpa [← CommRingCat.ofHom_comp] using congrArg CommRingCat.Hom.hom s.condition
      refine ⟨CommRingCat.ofHom (hdesc s.inl.hom s.inr.hom hs).choose, ?_, ?_, fun {m} hl hr ↦ ?_⟩
      · ext x; exact RingHom.congr_fun (hdesc s.inl.hom s.inr.hom hs).choose_spec.1.1 x
      · ext x; exact RingHom.congr_fun (hdesc s.inl.hom s.inr.hom hs).choose_spec.1.2 x
      · ext t; exact RingHom.congr_fun ((hdesc s.inl.hom s.inr.hom hs).unique
          ⟨by simpa [← CommRingCat.ofHom_comp] using congrArg CommRingCat.Hom.hom hl,
            by simpa [← CommRingCat.ofHom_comp] using congrArg CommRingCat.Hom.hom hr⟩
          (hdesc s.inl.hom s.inr.hom hs).choose_spec.1) t

/-- Pushout compatibility `ι₁ ∘ η_R = ι₂ ∘ η_L`. -/
theorem inl_comp_rightUnit : H.inl.comp H.rightUnit = H.inr.comp H.leftUnit := by
  simpa [← CommRingCat.ofHom_comp] using congrArg CommRingCat.Hom.hom H.isPushout.w

/-- Pointwise pushout compatibility `ι₁(η_R(a)) = ι₂(η_L(a))`. -/
theorem inl_rightUnit (a : A) : H.inl (H.rightUnit a) = H.inr (H.leftUnit a) :=
  RingHom.congr_fun H.inl_comp_rightUnit a

/-- Pointwise left counit retraction `ε(η_L(a)) = a`. -/
@[simp, grind =] theorem counit_leftUnit (a : A) : H.counit (H.leftUnit a) = a :=
  RingHom.congr_fun H.counit_comp_leftUnit a

/-- Pointwise right counit retraction `ε(η_R(a)) = a`. -/
@[simp, grind =] theorem counit_rightUnit (a : A) : H.counit (H.rightUnit a) = a :=
  RingHom.congr_fun H.counit_comp_rightUnit a

/-- Pointwise left unit compatibility `Δ(η_L(a)) = ι₁(η_L(a))`. -/
@[simp, grind =] theorem coproduct_leftUnit (a : A) :
    H.coproduct (H.leftUnit a) = H.inl (H.leftUnit a) :=
  RingHom.congr_fun H.coproduct_comp_leftUnit a

/-- Pointwise right unit compatibility `Δ(η_R(a)) = ι₂(η_R(a))`. -/
@[simp, grind =] theorem coproduct_rightUnit (a : A) :
    H.coproduct (H.rightUnit a) = H.inr (H.rightUnit a) :=
  RingHom.congr_fun H.coproduct_comp_rightUnit a

/-- Pointwise conjugation swap `c(η_L(a)) = η_R(a)`. -/
@[simp, grind =] theorem conjugation_leftUnit (a : A) :
    H.conjugation (H.leftUnit a) = H.rightUnit a := RingHom.congr_fun H.conjugation_comp_leftUnit a

/-- Pointwise conjugation swap `c(η_R(a)) = η_L(a)`. -/
@[simp, grind =] theorem conjugation_rightUnit (a : A) :
    H.conjugation (H.rightUnit a) = H.leftUnit a := RingHom.congr_fun H.conjugation_comp_rightUnit a

/-- Pointwise involution law `c(c(x)) = x`. -/
@[simp, grind =] theorem conjugation_conjugation (x : Γ) : H.conjugation (H.conjugation x) = x :=
  RingHom.congr_fun H.conjugation_comp_conjugation x

/-- Pointwise counit invariance `ε(c(x)) = ε(x)`. -/
@[simp, grind =] theorem counit_conjugation (x : Γ) : H.counit (H.conjugation x) = H.counit x :=
  RingHom.congr_fun H.counit_comp_conjugation x

/-- Universal pushout lift `⟨f, g⟩ : T →+* R` into any commutative ring `R`. -/
noncomputable def desc {R : Type u} [CommRing R] (f g : Γ →+* R)
    (hfg : f.comp H.rightUnit = g.comp H.leftUnit) : T →+* R :=
  (H.isPushout.desc (CommRingCat.ofHom f) (CommRingCat.ofHom g)
    (by simp [← CommRingCat.ofHom_comp, hfg])).hom

/-- Restriction of the pushout lift `H.desc f g hfg` along `H.inl` equals `f`. -/
@[simp, grind =] theorem desc_comp_inl {R : Type u} [CommRing R] (f g : Γ →+* R)
    (hfg : f.comp H.rightUnit = g.comp H.leftUnit) : (H.desc f g hfg).comp H.inl = f := by
  simpa [desc, ← CommRingCat.ofHom_comp] using
    congrArg CommRingCat.Hom.hom (H.isPushout.inl_desc (CommRingCat.ofHom f) (CommRingCat.ofHom g)
      (by simp [← CommRingCat.ofHom_comp, hfg]))

/-- Restriction of the pushout lift `H.desc f g hfg` along `H.inr` equals `g`. -/
@[simp, grind =] theorem desc_comp_inr {R : Type u} [CommRing R] (f g : Γ →+* R)
    (hfg : f.comp H.rightUnit = g.comp H.leftUnit) : (H.desc f g hfg).comp H.inr = g := by
  simpa [desc, ← CommRingCat.ofHom_comp] using
    congrArg CommRingCat.Hom.hom (H.isPushout.inr_desc (CommRingCat.ofHom f) (CommRingCat.ofHom g)
      (by simp [← CommRingCat.ofHom_comp, hfg]))

/-- Pointwise evaluation of `H.desc f g hfg` on `H.inl x`. -/
@[simp, grind =] theorem desc_inl {R : Type u} [CommRing R] (f g : Γ →+* R)
    (hfg : f.comp H.rightUnit = g.comp H.leftUnit) (x : Γ) : H.desc f g hfg (H.inl x) = f x :=
  RingHom.congr_fun (H.desc_comp_inl f g hfg) x

/-- Pointwise evaluation of `H.desc f g hfg` on `H.inr x`. -/
@[simp, grind =] theorem desc_inr {R : Type u} [CommRing R] (f g : Γ →+* R)
    (hfg : f.comp H.rightUnit = g.comp H.leftUnit) (x : Γ) : H.desc f g hfg (H.inr x) = g x :=
  RingHom.congr_fun (H.desc_comp_inr f g hfg) x

/-- Ring homomorphisms `T →+* R` are uniquely determined by restrictions along `inl` and `inr`. -/
theorem ringHom_ext {R : Type u} [CommRing R] {h₁ h₂ : T →+* R}
    (hl : h₁.comp H.inl = h₂.comp H.inl) (hr : h₁.comp H.inr = h₂.comp H.inr) : h₁ = h₂ := by
  have heq : CommRingCat.ofHom h₁ = CommRingCat.ofHom h₂ :=
    H.isPushout.hom_ext (by simp [← CommRingCat.ofHom_comp, hl])
      (by simp [← CommRingCat.ofHom_comp, hr])
  exact congrArg CommRingCat.Hom.hom heq

/-- Unfold characterization of `CommHopfAlgebroid.desc` by its factor restrictions. -/
theorem desc_def {R : Type u} [CommRing R] (f g : Γ →+* R)
    (hfg : f.comp H.rightUnit = g.comp H.leftUnit) (h : T →+* R) :
    h = H.desc f g hfg ↔ h.comp H.inl = f ∧ h.comp H.inr = g :=
  ⟨fun hh ↦ hh ▸ ⟨H.desc_comp_inl f g hfg, H.desc_comp_inr f g hfg⟩,
    fun ⟨hl, hr⟩ ↦ H.ringHom_ext (hl.trans (H.desc_comp_inl f g hfg).symm)
      (hr.trans (H.desc_comp_inr f g hfg).symm)⟩

/-- Bijection between compatible pairs `(f, g)` with `f ∘ η_R = g ∘ η_L` and maps `T →+* R`. -/
noncomputable def descEquiv (R : Type u) [CommRing R] :
    {p : (Γ →+* R) × (Γ →+* R) // p.1.comp H.rightUnit = p.2.comp H.leftUnit} ≃ (T →+* R) where
  toFun p := H.desc p.1.1 p.1.2 p.2
  invFun h := ⟨(h.comp H.inl, h.comp H.inr),
    by rw [RingHom.comp_assoc, RingHom.comp_assoc, H.inl_comp_rightUnit]⟩
  left_inv _ := Subtype.ext (Prod.ext (H.desc_comp_inl _ _ _) (H.desc_comp_inr _ _ _))
  right_inv _ := H.ringHom_ext (H.desc_comp_inl _ _ _) (H.desc_comp_inr _ _ _)

/-- Forward evaluation of `H.descEquiv R` sends a compatible pair `p` to
`H.desc p.1.1 p.1.2 p.2`. -/
@[simp, grind =] theorem descEquiv_apply {R : Type u} [CommRing R]
    (p : {p : (Γ →+* R) × (Γ →+* R) // p.1.comp H.rightUnit = p.2.comp H.leftUnit}) :
    H.descEquiv R p = H.desc p.1.1 p.1.2 p.2 := by rw [descEquiv]; rfl

/-- First component of `(H.descEquiv R).symm h` is `h.comp H.inl`. -/
@[simp, grind =] theorem descEquiv_symm_apply_fst {R : Type u} [CommRing R] (h : T →+* R) :
    ((H.descEquiv R).symm h).1.1 = h.comp H.inl := by rw [descEquiv]; rfl

/-- Second component of `(H.descEquiv R).symm h` is `h.comp H.inr`. -/
@[simp, grind =] theorem descEquiv_symm_apply_snd {R : Type u} [CommRing R] (h : T →+* R) :
    ((H.descEquiv R).symm h).1.2 = h.comp H.inr := by rw [descEquiv]; rfl

/-- Postcomposition naturality `φ ∘ ⟨f, g⟩ = ⟨φ ∘ f, φ ∘ g⟩` of `CommHopfAlgebroid.desc`. -/
theorem comp_desc {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    (f g : Γ →+* R) (hfg : f.comp H.rightUnit = g.comp H.leftUnit) :
    φ.comp (H.desc f g hfg) = H.desc (φ.comp f) (φ.comp g)
      (by rw [RingHom.comp_assoc, hfg, ← RingHom.comp_assoc]) :=
  H.ringHom_ext (by rw [RingHom.comp_assoc, desc_comp_inl, desc_comp_inl])
    (by rw [RingHom.comp_assoc, desc_comp_inr, desc_comp_inr])

/-- Coassociativity `⟨⟨γ₁, γ₂⟩ ∘ Δ, γ₃⟩ ∘ Δ = ⟨γ₁, ⟨γ₂, γ₃⟩ ∘ Δ⟩ ∘ Δ` for composable triples. -/
theorem coassoc_desc {R : Type u} [CommRing R] (γ₁ γ₂ γ₃ : Γ →+* R)
    (h₁₂ : γ₁.comp H.rightUnit = γ₂.comp H.leftUnit)
    (h₂₃ : γ₂.comp H.rightUnit = γ₃.comp H.leftUnit) :
    (H.desc ((H.desc γ₁ γ₂ h₁₂).comp H.coproduct) γ₃
        (by rw [RingHom.comp_assoc, H.coproduct_comp_rightUnit, ← RingHom.comp_assoc,
          H.desc_comp_inr, h₂₃])).comp H.coproduct =
      (H.desc γ₁ ((H.desc γ₂ γ₃ h₂₃).comp H.coproduct)
        (by rw [RingHom.comp_assoc, H.coproduct_comp_leftUnit, ← RingHom.comp_assoc,
          H.desc_comp_inl, h₁₂])).comp H.coproduct :=
  H.coassoc γ₁ γ₂ γ₃ _ _ _ _ (H.desc_comp_inl _ _ _) (H.desc_comp_inr _ _ _)
    (H.desc_comp_inl _ _ _) (H.desc_comp_inr _ _ _) (H.desc_comp_inl _ _ _) (H.desc_comp_inr _ _ _)
    (H.desc_comp_inl _ _ _) (H.desc_comp_inr _ _ _)
end BasicAPI

section CorepresentedGroupoid
variable {A Γ T : Type u} [CommRing A] [CommRing Γ] [CommRing T]
/-- Object carrier `G₀(R) = (A →+* R)` of the groupoid corepresented by `H` on `R`. -/
@[ext] structure CorepObj (H : CommHopfAlgebroid A Γ T) (R : Type u) [CommRing R] where
  /-- Underlying ring homomorphism `A →+* R`. -/
  hom : A →+* R

/-- Morphisms `{γ : Γ →+* R // γ ∘ η_L = x ∧ γ ∘ η_R = y}` of the corepresented groupoid. -/
@[ext] structure CorepHom (H : CommHopfAlgebroid A Γ T) {R : Type u} [CommRing R]
    (x y : H.CorepObj R) where
  /-- Underlying ring homomorphism `Γ →+* R`. -/
  hom : Γ →+* R
  /-- Source condition `γ ∘ η_L = x`. -/
  comp_leftUnit : hom.comp H.leftUnit = x.hom
  /-- Target condition `γ ∘ η_R = y`. -/
  comp_rightUnit : hom.comp H.rightUnit = y.hom

variable (H : CommHopfAlgebroid A Γ T)
/-- Identity morphism `x ∘ ε` on `x : H.CorepObj R`. -/
def CorepHom.id {R : Type u} [CommRing R] (x : H.CorepObj R) : H.CorepHom x x :=
  ⟨x.hom.comp H.counit, by rw [RingHom.comp_assoc, H.counit_comp_leftUnit, RingHom.comp_id],
    by rw [RingHom.comp_assoc, H.counit_comp_rightUnit, RingHom.comp_id]⟩

/-- Composition `⟨γ₁, γ₂⟩ ∘ Δ` of morphisms `γ₁ : x ⟶ y` and `γ₂ : y ⟶ z`. -/
noncomputable def CorepHom.comp {R : Type u} [CommRing R] {x y z : H.CorepObj R}
    (γ₁ : H.CorepHom x y) (γ₂ : H.CorepHom y z) : H.CorepHom x z :=
  ⟨(H.desc γ₁.hom γ₂.hom (γ₁.comp_rightUnit.trans γ₂.comp_leftUnit.symm)).comp H.coproduct,
    by rw [RingHom.comp_assoc, H.coproduct_comp_leftUnit, ← RingHom.comp_assoc, H.desc_comp_inl,
      γ₁.comp_leftUnit],
    by rw [RingHom.comp_assoc, H.coproduct_comp_rightUnit, ← RingHom.comp_assoc, H.desc_comp_inr,
      γ₂.comp_rightUnit]⟩

/-- Inverse morphism `γ ∘ c : y ⟶ x` of `γ : x ⟶ y`. -/
def CorepHom.inv {R : Type u} [CommRing R] {x y : H.CorepObj R}
    (γ : H.CorepHom x y) : H.CorepHom y x :=
  ⟨γ.hom.comp H.conjugation,
    by rw [RingHom.comp_assoc, H.conjugation_comp_leftUnit, γ.comp_rightUnit],
    by rw [RingHom.comp_assoc, H.conjugation_comp_rightUnit, γ.comp_leftUnit]⟩

/-- Underlying ring homomorphism of the identity morphism `CorepHom.id H x`. -/
@[simp, grind =] theorem CorepHom.id_hom {R : Type u} [CommRing R] (x : H.CorepObj R) :
    (CorepHom.id H x).hom = x.hom.comp H.counit := by rw [CorepHom.id]

/-- Underlying ring homomorphism of the composite morphism `CorepHom.comp H γ₁ γ₂`. -/
@[simp, grind =] theorem CorepHom.comp_hom {R : Type u} [CommRing R] {x y z : H.CorepObj R}
    (γ₁ : H.CorepHom x y) (γ₂ : H.CorepHom y z) :
    (CorepHom.comp H γ₁ γ₂).hom =
      (H.desc γ₁.hom γ₂.hom (γ₁.comp_rightUnit.trans γ₂.comp_leftUnit.symm)).comp H.coproduct := by
  rw [CorepHom.comp]

/-- Underlying ring homomorphism of the inverse morphism `CorepHom.inv H γ`. -/
@[simp, grind =] theorem CorepHom.inv_hom {R : Type u} [CommRing R] {x y : H.CorepObj R}
    (γ : H.CorepHom x y) : (CorepHom.inv H γ).hom = γ.hom.comp H.conjugation := by rw [CorepHom.inv]

private lemma corep_desc_coproduct {R : Type u} [CommRing R] (γ f g : Γ →+* R) (u v : Γ →+* Γ)
    (hfg : f.comp H.rightUnit = g.comp H.leftUnit) (huv : u.comp H.rightUnit = v.comp H.leftUnit)
    (hf : γ.comp u = f) (hg : γ.comp v = g) :
    (H.desc f g hfg).comp H.coproduct = γ.comp ((H.desc u v huv).comp H.coproduct) := by
  have hpull : H.desc f g hfg = γ.comp (H.desc u v huv) :=
    H.ringHom_ext (by rw [RingHom.comp_assoc, H.desc_comp_inl, H.desc_comp_inl, hf])
      (by rw [RingHom.comp_assoc, H.desc_comp_inr, H.desc_comp_inr, hg])
  rw [hpull, RingHom.comp_assoc]

/-- **Corepresented groupoid**: for every commutative ring `R`, `H.CorepObj R` with morphisms
`H.CorepHom x y` is a `CategoryTheory.Groupoid`. -/
noncomputable instance instGroupoidCorepObj (R : Type u) [CommRing R] :
    Groupoid (H.CorepObj R) where
  Hom x y := H.CorepHom x y; id x := CorepHom.id H x; comp γ₁ γ₂ := CorepHom.comp H γ₁ γ₂
  inv γ := CorepHom.inv H γ
  id_comp {_ _} γ := CorepHom.ext <| by
    have hc : (H.leftUnit.comp H.counit).comp H.rightUnit = (RingHom.id Γ).comp H.leftUnit := by
      rw [RingHom.comp_assoc, H.counit_comp_rightUnit, RingHom.comp_id, RingHom.id_comp]
    rw [CorepHom.comp_hom, H.corep_desc_coproduct γ.hom _ _ _ _ _ hc
      (by rw [CorepHom.id_hom, ← RingHom.comp_assoc, γ.comp_leftUnit]) (RingHom.comp_id _),
      H.left_counit_coproduct _ (H.desc_comp_inl _ _ hc) (H.desc_comp_inr _ _ hc), RingHom.comp_id]
  comp_id {_ _} γ := CorepHom.ext <| by
    have hc : (RingHom.id Γ).comp H.rightUnit = (H.rightUnit.comp H.counit).comp H.leftUnit := by
      rw [RingHom.comp_assoc, H.counit_comp_leftUnit, RingHom.comp_id, RingHom.id_comp]
    rw [CorepHom.comp_hom, H.corep_desc_coproduct γ.hom _ _ _ _ _ hc (RingHom.comp_id _)
      (by rw [CorepHom.id_hom, ← RingHom.comp_assoc, γ.comp_rightUnit]),
      H.right_counit_coproduct _ (H.desc_comp_inl _ _ hc) (H.desc_comp_inr _ _ hc), RingHom.comp_id]
  assoc _ _ _ := CorepHom.ext <| by simp only [CorepHom.comp_hom]; exact H.coassoc_desc _ _ _ _ _
  inv_comp {_ _} γ := CorepHom.ext <| by
    have hc : H.conjugation.comp H.rightUnit = (RingHom.id Γ).comp H.leftUnit := by
      rw [H.conjugation_comp_rightUnit, RingHom.id_comp]
    rw [CorepHom.comp_hom, CorepHom.id_hom, H.corep_desc_coproduct γ.hom _ _ _ _ _ hc
      (CorepHom.inv_hom H γ).symm (RingHom.comp_id _),
      H.left_conjugation_coproduct _ (H.desc_comp_inl _ _ hc) (H.desc_comp_inr _ _ hc),
      ← RingHom.comp_assoc, γ.comp_rightUnit]
  comp_inv {_ _} γ := CorepHom.ext <| by
    have hc : (RingHom.id Γ).comp H.rightUnit = H.conjugation.comp H.leftUnit := by
      rw [H.conjugation_comp_leftUnit, RingHom.id_comp]
    rw [CorepHom.comp_hom, CorepHom.id_hom, H.corep_desc_coproduct γ.hom _ _ _ _ _ hc
      (RingHom.comp_id _) (CorepHom.inv_hom H γ).symm,
      H.right_conjugation_coproduct _ (H.desc_comp_inl _ _ hc) (H.desc_comp_inr _ _ hc),
      ← RingHom.comp_assoc, γ.comp_leftUnit]

@[simp] private lemma comp_eqToHom_hom {R : Type u} [CommRing R] {x y z : H.CorepObj R}
    (γ : x ⟶ y) (h : y = z) : (γ ≫ eqToHom h).hom = γ.hom := by
  cases h; rw [eqToHom_refl, Category.comp_id]

@[simp] private lemma eqToHom_comp_hom {R : Type u} [CommRing R] {x y z : H.CorepObj R}
    (h : x = y) (γ : y ⟶ z) : (eqToHom h ≫ γ).hom = γ.hom := by
  cases h; rw [eqToHom_refl, Category.id_comp]

/-- Covariant functoriality `G(R) ⥤ G(S)` of the corepresented groupoid along `φ : R →+* S`. -/
noncomputable def mapCorepFunctor {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) : H.CorepObj R ⥤ H.CorepObj S where
  obj x := ⟨φ.comp x.hom⟩
  map γ := ⟨φ.comp γ.hom, by rw [RingHom.comp_assoc, γ.comp_leftUnit],
    by rw [RingHom.comp_assoc, γ.comp_rightUnit]⟩
  map_id x := CorepHom.ext <| by
    change φ.comp (CorepHom.id H x).hom = (CorepHom.id H ⟨φ.comp x.hom⟩).hom
    rw [CorepHom.id_hom, CorepHom.id_hom, RingHom.comp_assoc]
  map_comp γ₁ γ₂ := CorepHom.ext <| by
    change φ.comp (CorepHom.comp H γ₁ γ₂).hom = (CorepHom.comp H _ _).hom
    rw [CorepHom.comp_hom, CorepHom.comp_hom, ← RingHom.comp_assoc, H.comp_desc]

/-- Object action of `H.mapCorepFunctor φ`: postcomposes `x.hom` with `φ`. -/
@[simp, grind =] theorem mapCorepFunctor_obj_hom {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (x : H.CorepObj R) :
    ((H.mapCorepFunctor φ).obj x).hom = φ.comp x.hom := by rw [mapCorepFunctor]

/-- Morphism action of `H.mapCorepFunctor φ`: postcomposes `γ.hom` with `φ`. -/
@[simp, grind =] theorem mapCorepFunctor_map_hom {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) {x y : H.CorepObj R} (γ : x ⟶ y) :
    ((H.mapCorepFunctor φ).map γ).hom = φ.comp γ.hom := by rw [mapCorepFunctor]

/-- Identity law for `mapCorepFunctor`: `H.mapCorepFunctor (RingHom.id R) = 𝟭 (H.CorepObj R)`. -/
@[simp, grind =] theorem mapCorepFunctor_id (R : Type u) [CommRing R] :
    H.mapCorepFunctor (RingHom.id R) = 𝟭 (H.CorepObj R) := by
  have hobj (x : H.CorepObj R) : (H.mapCorepFunctor (RingHom.id R)).obj x = x :=
    CorepObj.ext (by rw [mapCorepFunctor_obj_hom, RingHom.id_comp])
  refine CategoryTheory.Functor.ext_of_iso
    (NatIso.ofComponents (fun x ↦ eqToIso (hobj x)) fun _ ↦ CorepHom.ext ?_) hobj (fun _ ↦ rfl)
  simp only [eqToIso.hom, comp_eqToHom_hom, eqToHom_comp_hom, Functor.id_map,
    mapCorepFunctor_map_hom, RingHom.id_comp]

/-- Functoriality of `mapCorepFunctor` under ring homomorphism composition `ψ ∘ φ`. -/
theorem mapCorepFunctor_comp {R S Q : Type u}
    [CommRing R] [CommRing S] [CommRing Q] (φ : R →+* S) (ψ : S →+* Q) :
    H.mapCorepFunctor (ψ.comp φ) = H.mapCorepFunctor φ ⋙ H.mapCorepFunctor ψ := by
  have hobj (x : H.CorepObj R) :
      (H.mapCorepFunctor (ψ.comp φ)).obj x = (H.mapCorepFunctor φ ⋙ H.mapCorepFunctor ψ).obj x :=
    CorepObj.ext (by simp [RingHom.comp_assoc])
  refine CategoryTheory.Functor.ext_of_iso
    (NatIso.ofComponents (fun x ↦ eqToIso (hobj x)) fun _ ↦ CorepHom.ext ?_) hobj (fun _ ↦ rfl)
  simp only [eqToIso.hom, comp_eqToHom_hom, eqToHom_comp_hom, Functor.comp_map,
    mapCorepFunctor_map_hom, RingHom.comp_assoc]
end CorepresentedGroupoid

section InvariantIdeals
variable {A Γ T : Type u} [CommRing A] [CommRing Γ] [CommRing T] (H : CommHopfAlgebroid A Γ T)

/-- An ideal `I` of `A` is **invariant** for `H` if `I.map H.leftUnit = I.map H.rightUnit`. -/
def IsInvariantIdeal (I : Ideal A) : Prop := I.map H.leftUnit = I.map H.rightUnit

/-- Unfold `CommHopfAlgebroid.IsInvariantIdeal`. -/
@[simp, grind =] theorem isInvariantIdeal_iff (I : Ideal A) :
    H.IsInvariantIdeal I ↔ I.map H.leftUnit = I.map H.rightUnit := Iff.rfl

variable {H}
/-- Equality `I.map H.leftUnit = I.map H.rightUnit` extracted from `H.IsInvariantIdeal I`. -/
theorem IsInvariantIdeal.map_leftUnit_eq_map_rightUnit {I : Ideal A} (hI : H.IsInvariantIdeal I) :
    I.map H.leftUnit = I.map H.rightUnit := hI

/-- For any invariant ideal `I` and `γ : Γ →+* R`, `I ≤ ker(γ ∘ η_L) ↔ I ≤ ker(γ ∘ η_R)`. -/
theorem IsInvariantIdeal.le_ker_comp_leftUnit_iff {R : Type*} [CommRing R] {I : Ideal A}
    (hI : H.IsInvariantIdeal I) (γ : Γ →+* R) :
    I ≤ RingHom.ker (γ.comp H.leftUnit) ↔ I ≤ RingHom.ker (γ.comp H.rightUnit) := by
  rw [← RingHom.comap_ker, ← RingHom.comap_ker, ← Ideal.map_le_iff_le_comap,
    ← Ideal.map_le_iff_le_comap, hI.map_leftUnit_eq_map_rightUnit]

/-- **Kernel invariance characterization**: `I` is invariant for `H` iff for every commutative ring
`R` (at universe `u`) and every `γ : Γ →+* R`, `I ≤ ker(γ ∘ η_L) ↔ I ≤ ker(γ ∘ η_R)`. -/
theorem isInvariantIdeal_iff_ker (H : CommHopfAlgebroid A Γ T) (I : Ideal A) :
    H.IsInvariantIdeal I ↔ ∀ {R : Type u} [CommRing R] (γ : Γ →+* R),
      I ≤ RingHom.ker (γ.comp H.leftUnit) ↔ I ≤ RingHom.ker (γ.comp H.rightUnit) := by
  refine ⟨fun hI R _ γ ↦ hI.le_ker_comp_leftUnit_iff γ, fun hker ↦ le_antisymm ?_ ?_⟩
  · have hL := (hker (Ideal.Quotient.mk (I.map H.rightUnit))).mpr
      (by rw [← RingHom.comap_ker, ← Ideal.map_le_iff_le_comap, Ideal.mk_ker])
    rwa [← RingHom.comap_ker, ← Ideal.map_le_iff_le_comap, Ideal.mk_ker] at hL
  · have hR := (hker (Ideal.Quotient.mk (I.map H.leftUnit))).mp
      (by rw [← RingHom.comap_ker, ← Ideal.map_le_iff_le_comap, Ideal.mk_ker])
    rwa [← RingHom.comap_ker, ← Ideal.map_le_iff_le_comap, Ideal.mk_ker] at hR

/-- The zero ideal `⊥` is invariant for every commutative Hopf algebroid. -/
theorem IsInvariantIdeal.bot (H : CommHopfAlgebroid A Γ T) : H.IsInvariantIdeal ⊥ := by
  simp [IsInvariantIdeal]

/-- The unit ideal `⊤` is invariant for every commutative Hopf algebroid. -/
theorem IsInvariantIdeal.top (H : CommHopfAlgebroid A Γ T) : H.IsInvariantIdeal ⊤ := by
  rw [isInvariantIdeal_iff, Ideal.map_top, Ideal.map_top]

/-- Binary sums `I ⊔ J` of invariant ideals are invariant. -/
theorem IsInvariantIdeal.sup {I J : Ideal A} (hI : H.IsInvariantIdeal I)
    (hJ : H.IsInvariantIdeal J) : H.IsInvariantIdeal (I ⊔ J) := by
  rw [isInvariantIdeal_iff, Ideal.map_sup, Ideal.map_sup, hI.map_leftUnit_eq_map_rightUnit,
    hJ.map_leftUnit_eq_map_rightUnit]

/-- Arbitrary suprema `⨆ i, I i` of invariant ideals are invariant. -/
theorem IsInvariantIdeal.iSup {ι : Sort*} {I : ι → Ideal A}
    (hI : ∀ i, H.IsInvariantIdeal (I i)) : H.IsInvariantIdeal (⨆ i, I i) := by
  rw [isInvariantIdeal_iff, Ideal.map_iSup, Ideal.map_iSup]
  exact iSup_congr fun i ↦ (hI i).map_leftUnit_eq_map_rightUnit

/-- Products `I * J` of invariant ideals are invariant. -/
theorem IsInvariantIdeal.mul {I J : Ideal A} (hI : H.IsInvariantIdeal I)
    (hJ : H.IsInvariantIdeal J) : H.IsInvariantIdeal (I * J) := by
  rw [isInvariantIdeal_iff, Ideal.map_mul, Ideal.map_mul, hI.map_leftUnit_eq_map_rightUnit,
    hJ.map_leftUnit_eq_map_rightUnit]

/-- **Conjugation symmetry**: `(I.map H.leftUnit).map H.conjugation = I.map H.leftUnit`. -/
theorem IsInvariantIdeal.map_conjugation {I : Ideal A} (hI : H.IsInvariantIdeal I) :
    (I.map H.leftUnit).map H.conjugation = I.map H.leftUnit := by
  rw [Ideal.map_map, H.conjugation_comp_leftUnit, ← hI.map_leftUnit_eq_map_rightUnit]

/-- **Counit retraction**: for every ideal `I` of `A`, `(I.map H.leftUnit).map H.counit = I`. -/
@[simp, grind =] theorem map_counit_map_leftUnit (H : CommHopfAlgebroid A Γ T) (I : Ideal A) :
    (I.map H.leftUnit).map H.counit = I := by
  rw [Ideal.map_map, H.counit_comp_leftUnit, Ideal.map_id]

/-- Counit retraction along the right unit for an invariant ideal `I`. -/
theorem IsInvariantIdeal.map_counit {I : Ideal A} (hI : H.IsInvariantIdeal I) :
    (I.map H.rightUnit).map H.counit = I := by
  rw [← hI.map_leftUnit_eq_map_rightUnit, H.map_counit_map_leftUnit]
end InvariantIdeals

section QuotientHopfAlgebroid
variable {A Γ T : Type u} [CommRing A] [CommRing Γ] [CommRing T] (H : CommHopfAlgebroid A Γ T)

/-- Pushout ideal `IT = ι₁(IΓ)T ⊔ ι₂(IΓ)T` in `T` associated to an ideal `I` of `A`. -/
def quotientPushoutIdeal (I : Ideal A) : Ideal T :=
  (I.map H.leftUnit).map H.inl ⊔ (I.map H.leftUnit).map H.inr

/-- Unfold `CommHopfAlgebroid.quotientPushoutIdeal`. -/
theorem quotientPushoutIdeal_def (I : Ideal A) :
    H.quotientPushoutIdeal I = (I.map H.leftUnit).map H.inl ⊔ (I.map H.leftUnit).map H.inr := by
  rw [quotientPushoutIdeal]

/-- **Unconditional coproduct invariance**: `Δ(I.map H.leftUnit) ≤ H.quotientPushoutIdeal I`. -/
theorem map_coproduct_le_quotientPushoutIdeal (I : Ideal A) :
    (I.map H.leftUnit).map H.coproduct ≤ H.quotientPushoutIdeal I := by
  rw [Ideal.map_map, H.coproduct_comp_leftUnit, ← Ideal.map_map, quotientPushoutIdeal_def]
  exact le_sup_left

private def quotLiftMap {R₁ R₂ : Type u} [CommRing R₁] [CommRing R₂]
    (J₁ : Ideal R₁) (J₂ : Ideal R₂) (φ : R₁ →+* R₂) (hJ : J₁.map φ ≤ J₂) : R₁ ⧸ J₁ →+* R₂ ⧸ J₂ :=
  Ideal.Quotient.lift J₁ ((Ideal.Quotient.mk J₂).comp φ) fun _ hx ↦
    Ideal.Quotient.eq_zero_iff_mem.mpr (hJ (Ideal.mem_map_of_mem φ hx))

@[simp] private lemma quotLiftMap_mk {R₁ R₂ : Type u} [CommRing R₁] [CommRing R₂]
    (J₁ : Ideal R₁) (J₂ : Ideal R₂) (φ : R₁ →+* R₂) (hJ : J₁.map φ ≤ J₂) (x : R₁) :
    quotLiftMap J₁ J₂ φ hJ (Ideal.Quotient.mk J₁ x) = Ideal.Quotient.mk J₂ (φ x) := rfl

private lemma quotient_desc_le_ker {I : Ideal A} {R : Type u} [CommRing R]
    (f g : Γ ⧸ I.map H.leftUnit →+* R)
    (hfg : (f.comp (Ideal.Quotient.mk _)).comp H.rightUnit =
      (g.comp (Ideal.Quotient.mk _)).comp H.leftUnit) :
    H.quotientPushoutIdeal I ≤
      RingHom.ker (H.desc (f.comp (Ideal.Quotient.mk _)) (g.comp (Ideal.Quotient.mk _)) hfg) := by
  rw [quotientPushoutIdeal_def, sup_le_iff]
  refine ⟨Ideal.map_le_iff_le_comap.mpr ?_, Ideal.map_le_iff_le_comap.mpr ?_⟩ <;> intro x hx
  · change H.desc _ _ hfg (H.inl x) = 0
    rw [H.desc_inl, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
  · change H.desc _ _ hfg (H.inr x) = 0
    rw [H.desc_inr, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]

private lemma quotient_pull_coproduct {I : Ideal A}
    {h : T ⧸ H.quotientPushoutIdeal I →+* Γ ⧸ I.map H.leftUnit}
    {f g : Γ →+* Γ} (hfg : f.comp H.rightUnit = g.comp H.leftUnit)
    (hl : ∀ x : Γ, h (Ideal.Quotient.mk _ (H.inl x)) = Ideal.Quotient.mk _ (f x))
    (hr : ∀ x : Γ, h (Ideal.Quotient.mk _ (H.inr x)) = Ideal.Quotient.mk _ (g x)) :
    (h.comp (Ideal.Quotient.mk (H.quotientPushoutIdeal I))).comp H.coproduct =
      (Ideal.Quotient.mk (I.map H.leftUnit)).comp ((H.desc f g hfg).comp H.coproduct) := by
  have hpull : h.comp (Ideal.Quotient.mk (H.quotientPushoutIdeal I)) =
      (Ideal.Quotient.mk (I.map H.leftUnit)).comp (H.desc f g hfg) :=
    H.ringHom_ext (RingHom.ext fun x ↦ by simpa using hl x)
      (RingHom.ext fun x ↦ by simpa using hr x)
  rw [hpull, RingHom.comp_assoc]

/-- **Quotient commutative Hopf algebroid**: for any invariant ideal `I` of `A`, the quotients
`(A ⧸ I, Γ ⧸ I.map H.leftUnit, T ⧸ H.quotientPushoutIdeal I)` form a commutative Hopf algebroid. -/
noncomputable def quotient {I : Ideal A} (hI : H.IsInvariantIdeal I) :
    CommHopfAlgebroid (A ⧸ I) (Γ ⧸ I.map H.leftUnit) (T ⧸ H.quotientPushoutIdeal I) where
  leftUnit := quotLiftMap I _ H.leftUnit le_rfl
  rightUnit := quotLiftMap I _ H.rightUnit hI.map_leftUnit_eq_map_rightUnit.symm.le
  counit := quotLiftMap _ I H.counit (H.map_counit_map_leftUnit I).le
  conjugation := quotLiftMap _ _ H.conjugation hI.map_conjugation.le
  inl := quotLiftMap _ _ H.inl (by rw [quotientPushoutIdeal_def]; exact le_sup_left)
  inr := quotLiftMap _ _ H.inr (by rw [quotientPushoutIdeal_def]; exact le_sup_right)
  coproduct := quotLiftMap _ _ H.coproduct (H.map_coproduct_le_quotientPushoutIdeal I)
  isPushout := isPushout_of_existsUnique
    (Ideal.Quotient.ringHom_ext <| RingHom.ext fun a ↦ by simp [H.inl_rightUnit a])
    fun f g hfg ↦ by
      have hfg' : (f.comp (Ideal.Quotient.mk _)).comp H.rightUnit =
          (g.comp (Ideal.Quotient.mk _)).comp H.leftUnit := RingHom.ext fun a ↦ by
        simpa using RingHom.congr_fun hfg (Ideal.Quotient.mk I a)
      let qLift : T ⧸ H.quotientPushoutIdeal I →+* _ := Ideal.Quotient.lift _
        (H.desc (f.comp (Ideal.Quotient.mk _)) (g.comp (Ideal.Quotient.mk _)) hfg')
        fun _ ht ↦ H.quotient_desc_le_ker f g hfg' ht
      have hql (x : Γ) : qLift (Ideal.Quotient.mk _ (H.inl x)) = f (Ideal.Quotient.mk _ x) :=
        H.desc_inl (f.comp (Ideal.Quotient.mk _)) (g.comp (Ideal.Quotient.mk _)) hfg' x
      have hqr (x : Γ) : qLift (Ideal.Quotient.mk _ (H.inr x)) = g (Ideal.Quotient.mk _ x) :=
        H.desc_inr (f.comp (Ideal.Quotient.mk _)) (g.comp (Ideal.Quotient.mk _)) hfg' x
      exact ⟨qLift,
        ⟨Ideal.Quotient.ringHom_ext <| RingHom.ext fun x ↦ by simpa using hql x,
          Ideal.Quotient.ringHom_ext <| RingHom.ext fun x ↦ by simpa using hqr x⟩,
        fun h ⟨hl, hr⟩ ↦ Ideal.Quotient.ringHom_ext <| H.ringHom_ext
          (RingHom.ext fun x ↦ by
            simpa [← hql x] using RingHom.congr_fun hl (Ideal.Quotient.mk _ x))
          (RingHom.ext fun x ↦ by
            simpa [← hqr x] using RingHom.congr_fun hr (Ideal.Quotient.mk _ x))⟩
  counit_comp_leftUnit := Ideal.Quotient.ringHom_ext <| RingHom.ext fun _ ↦ by simp
  counit_comp_rightUnit := Ideal.Quotient.ringHom_ext <| RingHom.ext fun _ ↦ by simp
  coproduct_comp_leftUnit := Ideal.Quotient.ringHom_ext <| RingHom.ext fun _ ↦ by simp
  coproduct_comp_rightUnit := Ideal.Quotient.ringHom_ext <| RingHom.ext fun _ ↦ by simp
  left_counit_coproduct h hl hr := by
    have hc : (H.leftUnit.comp H.counit).comp H.rightUnit = (RingHom.id Γ).comp H.leftUnit := by
      rw [RingHom.comp_assoc, H.counit_comp_rightUnit, RingHom.comp_id, RingHom.id_comp]
    have hcomp := (H.quotient_pull_coproduct hc
      (fun x ↦ by simpa using RingHom.congr_fun hl (Ideal.Quotient.mk _ x))
      (fun x ↦ by simpa using RingHom.congr_fun hr (Ideal.Quotient.mk _ x))).trans
      (congrArg _ (H.left_counit_coproduct _ (H.desc_comp_inl _ _ hc) (H.desc_comp_inr _ _ hc)))
    exact Ideal.Quotient.ringHom_ext <| RingHom.ext fun x ↦ by simpa using RingHom.congr_fun hcomp x
  right_counit_coproduct h hl hr := by
    have hc : (RingHom.id Γ).comp H.rightUnit = (H.rightUnit.comp H.counit).comp H.leftUnit := by
      rw [RingHom.comp_assoc, H.counit_comp_leftUnit, RingHom.comp_id, RingHom.id_comp]
    have hcomp := (H.quotient_pull_coproduct hc
      (fun x ↦ by simpa using RingHom.congr_fun hl (Ideal.Quotient.mk _ x))
      (fun x ↦ by simpa using RingHom.congr_fun hr (Ideal.Quotient.mk _ x))).trans
      (congrArg _ (H.right_counit_coproduct _ (H.desc_comp_inl _ _ hc) (H.desc_comp_inr _ _ hc)))
    exact Ideal.Quotient.ringHom_ext <| RingHom.ext fun x ↦ by simpa using RingHom.congr_fun hcomp x
  conjugation_comp_leftUnit := Ideal.Quotient.ringHom_ext <| RingHom.ext fun _ ↦ by simp
  conjugation_comp_rightUnit := Ideal.Quotient.ringHom_ext <| RingHom.ext fun _ ↦ by simp
  conjugation_comp_conjugation := Ideal.Quotient.ringHom_ext <| RingHom.ext fun _ ↦ by simp
  counit_comp_conjugation := Ideal.Quotient.ringHom_ext <| RingHom.ext fun _ ↦ by simp
  left_conjugation_coproduct h hl hr := by
    have hc : H.conjugation.comp H.rightUnit = (RingHom.id Γ).comp H.leftUnit := by
      rw [H.conjugation_comp_rightUnit, RingHom.id_comp]
    have hcomp := (H.quotient_pull_coproduct hc
      (fun x ↦ by simpa using RingHom.congr_fun hl (Ideal.Quotient.mk _ x))
      (fun x ↦ by simpa using RingHom.congr_fun hr (Ideal.Quotient.mk _ x))).trans
      (congrArg _
        (H.left_conjugation_coproduct _ (H.desc_comp_inl _ _ hc) (H.desc_comp_inr _ _ hc)))
    exact Ideal.Quotient.ringHom_ext <| RingHom.ext fun x ↦ by simpa using RingHom.congr_fun hcomp x
  right_conjugation_coproduct h hl hr := by
    have hc : (RingHom.id Γ).comp H.rightUnit = H.conjugation.comp H.leftUnit := by
      rw [H.conjugation_comp_leftUnit, RingHom.id_comp]
    have hcomp := (H.quotient_pull_coproduct hc
      (fun x ↦ by simpa using RingHom.congr_fun hl (Ideal.Quotient.mk _ x))
      (fun x ↦ by simpa using RingHom.congr_fun hr (Ideal.Quotient.mk _ x))).trans
      (congrArg _
        (H.right_conjugation_coproduct _ (H.desc_comp_inl _ _ hc) (H.desc_comp_inr _ _ hc)))
    exact Ideal.Quotient.ringHom_ext <| RingHom.ext fun x ↦ by simpa using RingHom.congr_fun hcomp x
  coassoc γ₁ γ₂ γ₃ h₁₂ h₂₃ h₁₂_₃ h₁_₂₃ h1l h1r h2l h2r h3l h3r h4l h4r := by
    set πΓ := Ideal.Quotient.mk (I.map H.leftUnit)
    set πT := Ideal.Quotient.mk (H.quotientPushoutIdeal I)
    have hco := H.coassoc (γ₁.comp πΓ) (γ₂.comp πΓ) (γ₃.comp πΓ)
      (h₁₂.comp πT) (h₂₃.comp πT) (h₁₂_₃.comp πT) (h₁_₂₃.comp πT)
      (by ext x; simpa [πT, πΓ] using RingHom.congr_fun h1l (πΓ x))
      (by ext x; simpa [πT, πΓ] using RingHom.congr_fun h1r (πΓ x))
      (by ext x; simpa [πT, πΓ] using RingHom.congr_fun h2l (πΓ x))
      (by ext x; simpa [πT, πΓ] using RingHom.congr_fun h2r (πΓ x))
      (by ext x; simpa [πT, πΓ] using RingHom.congr_fun h3l (πΓ x))
      (by ext x; simpa [πT, πΓ] using RingHom.congr_fun h3r (πΓ x))
      (by ext x; simpa [πT, πΓ] using RingHom.congr_fun h4l (πΓ x))
      (by ext x; simpa [πT, πΓ] using RingHom.congr_fun h4r (πΓ x))
    exact Ideal.Quotient.ringHom_ext <| RingHom.ext fun x ↦ by
      simpa [πT, πΓ] using RingHom.congr_fun hco x

/-- Evaluation of the left unit of `H.quotient hI` on a quotient class. -/
@[simp, grind =] theorem quotient_leftUnit_mk {I : Ideal A} (hI : H.IsInvariantIdeal I) (a : A) :
    (H.quotient hI).leftUnit (Ideal.Quotient.mk I a) =
      Ideal.Quotient.mk (I.map H.leftUnit) (H.leftUnit a) := by rw [quotient]; rfl

/-- Evaluation of the right unit of `H.quotient hI` on a quotient class. -/
@[simp, grind =] theorem quotient_rightUnit_mk {I : Ideal A} (hI : H.IsInvariantIdeal I) (a : A) :
    (H.quotient hI).rightUnit (Ideal.Quotient.mk I a) =
      Ideal.Quotient.mk (I.map H.leftUnit) (H.rightUnit a) := by rw [quotient]; rfl

/-- Evaluation of the counit of `H.quotient hI` on a quotient class. -/
@[simp, grind =] theorem quotient_counit_mk {I : Ideal A} (hI : H.IsInvariantIdeal I) (x : Γ) :
    (H.quotient hI).counit (Ideal.Quotient.mk (I.map H.leftUnit) x) =
      Ideal.Quotient.mk I (H.counit x) := by rw [quotient]; rfl

/-- Evaluation of the conjugation of `H.quotient hI` on a quotient class. -/
@[simp, grind =] theorem quotient_conjugation_mk {I : Ideal A} (hI : H.IsInvariantIdeal I) (x : Γ) :
    (H.quotient hI).conjugation (Ideal.Quotient.mk (I.map H.leftUnit) x) =
      Ideal.Quotient.mk (I.map H.leftUnit) (H.conjugation x) := by rw [quotient]; rfl

/-- Evaluation of the coproduct of `H.quotient hI` on a quotient class. -/
@[simp, grind =] theorem quotient_coproduct_mk {I : Ideal A} (hI : H.IsInvariantIdeal I) (x : Γ) :
    (H.quotient hI).coproduct (Ideal.Quotient.mk (I.map H.leftUnit) x) =
      Ideal.Quotient.mk (H.quotientPushoutIdeal I) (H.coproduct x) := by rw [quotient]; rfl
end QuotientHopfAlgebroid

section PairGroupoidWitness
private def pairLeftUnit : (Bool → ℤ) →+* (Bool × Bool → ℤ) where
  toFun a p := a p.1; map_one' := rfl; map_mul' _ _ := rfl; map_zero' := rfl; map_add' _ _ := rfl

private def pairRightUnit : (Bool → ℤ) →+* (Bool × Bool → ℤ) where
  toFun a p := a p.2; map_one' := rfl; map_mul' _ _ := rfl; map_zero' := rfl; map_add' _ _ := rfl

private def pairCounit : (Bool × Bool → ℤ) →+* (Bool → ℤ) where
  toFun g i := g (i, i); map_one' := rfl; map_mul' _ _ := rfl; map_zero' := rfl; map_add' _ _ := rfl

private def pairConj : (Bool × Bool → ℤ) →+* (Bool × Bool → ℤ) where
  toFun g p := g (p.2, p.1)
  map_one' := rfl; map_mul' _ _ := rfl; map_zero' := rfl; map_add' _ _ := rfl

private def pairInl : (Bool × Bool → ℤ) →+* (Bool × Bool × Bool → ℤ) where
  toFun g p := g (p.1, p.2.1)
  map_one' := rfl; map_mul' _ _ := rfl; map_zero' := rfl; map_add' _ _ := rfl

private def pairInr : (Bool × Bool → ℤ) →+* (Bool × Bool × Bool → ℤ) where
  toFun g p := g (p.2.1, p.2.2)
  map_one' := rfl; map_mul' _ _ := rfl; map_zero' := rfl; map_add' _ _ := rfl

private def pairCoprod : (Bool × Bool → ℤ) →+* (Bool × Bool × Bool → ℤ) where
  toFun g p := g (p.1, p.2.2)
  map_one' := rfl; map_mul' _ _ := rfl; map_zero' := rfl; map_add' _ _ := rfl

private def sumB {R : Type} [Add R] (u : Bool → R) : R := u false + u true

private lemma sumB_add {R : Type} [AddCommSemigroup R] (u v : Bool → R) :
    sumB (fun x ↦ u x + v x) = sumB u + sumB v := by simp only [sumB]; ac_rfl

private lemma sumB_zero {R : Type} [AddZeroClass R] : sumB (fun _ ↦ (0 : R)) = 0 := by
  simp [sumB]

private lemma sumB_comm {R : Type} [AddCommSemigroup R] (u : Bool → Bool → R) :
    sumB (fun a ↦ sumB (u a)) = sumB (fun b ↦ sumB fun a ↦ u a b) := by
  simp only [sumB]; ac_rfl

private lemma mul_sumB {R : Type} [NonUnitalNonAssocSemiring R] (r : R) (u : Bool → R) :
    r * sumB u = sumB fun x ↦ r * u x := by simp [sumB, mul_add]

private lemma sumB_mul {R : Type} [NonUnitalNonAssocSemiring R] (u : Bool → R) (r : R) :
    sumB u * r = sumB fun x ↦ u x * r := by simp [sumB, add_mul]

private lemma sumB_ite_eq {R : Type} [AddZeroClass R] (a : Bool) (u : Bool → R) :
    sumB (fun x ↦ if a = x then u x else 0) = u a := by cases a <;> simp [sumB]

private lemma sumB_congr {R : Type} [Add R] {u v : Bool → R} (h : ∀ x, u x = v x) :
    sumB u = sumB v := by simp [sumB, h]

private lemma map_sumB {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (u : Bool → R) :
    f (sumB u) = sumB fun x ↦ f (u x) := by simp [sumB, map_add]

private def pairE (a b : Bool) : Bool × Bool → ℤ := fun p ↦ if p = (a, b) then 1 else 0

private def pairA (j : Bool) : Bool → ℤ := fun i ↦ if i = j then 1 else 0

private lemma pairE_mul (a b a' b' : Bool) :
    pairE a b * pairE a' b' = if (a, b) = (a', b') then pairE a b else 0 := by
  funext ⟨x, y⟩; cases a <;> cases b <;> cases a' <;> cases b' <;> cases x <;> cases y <;> decide

private lemma pair_decomp (t : Bool × Bool × Bool → ℤ) :
    t = sumB fun a ↦ sumB fun b ↦ sumB fun c ↦
      (t (a, b, c) : Bool × Bool × Bool → ℤ) * (pairInl (pairE a b) * pairInr (pairE b c)) := by
  funext ⟨a, b, c⟩; cases a <;> cases b <;> cases c <;> simp [sumB, pairInl, pairInr, pairE]

private lemma pair_decomp2 (x : Bool × Bool → ℤ) :
    x = sumB fun a ↦ sumB fun b ↦ (x (a, b) : Bool × Bool → ℤ) * pairE a b := by
  funext ⟨a, b⟩; cases a <;> cases b <;> simp [sumB, pairE]

private def pairDescFun {R : Type} [CommRing R] (f g : (Bool × Bool → ℤ) →+* R)
    (t : Bool × Bool × Bool → ℤ) : R :=
  sumB fun a ↦ sumB fun b ↦ sumB fun c ↦ (t (a, b, c) : R) * (f (pairE a b) * g (pairE b c))

private lemma pairE_hom_mul {R : Type} [CommRing R] (f : (Bool × Bool → ℤ) →+* R)
    (a b a' b' : Bool) :
    f (pairE a b) * f (pairE a' b') = if (a, b) = (a', b') then f (pairE a b) else 0 := by
  rw [← map_mul, pairE_mul]; split_ifs <;> simp

private lemma pairB_mul {R : Type} [CommRing R] (f g : (Bool × Bool → ℤ) →+* R)
    (a b c a' b' c' : Bool) :
    (f (pairE a b) * g (pairE b c)) * (f (pairE a' b') * g (pairE b' c')) =
      if a = a' then (if b = b' then (if c = c' then f (pairE a b) * g (pairE b c) else 0)
        else 0) else 0 := by
  calc (f (pairE a b) * g (pairE b c)) * (f (pairE a' b') * g (pairE b' c'))
      = (f (pairE a b) * f (pairE a' b')) * (g (pairE b c) * g (pairE b' c')) := by ring
    _ = _ := by
        rw [pairE_hom_mul, pairE_hom_mul]
        by_cases ha : a = a' <;> by_cases hb : b = b' <;> by_cases hc : c = c' <;>
          simp [ha, hb, hc]

private lemma pairE_sum_one {R : Type} [CommRing R] (f : (Bool × Bool → ℤ) →+* R) :
    sumB (fun a ↦ sumB fun b ↦ f (pairE a b)) = 1 := by
  simp_rw [← map_sumB]
  rw [← map_one f]
  congr 1; funext ⟨a, b⟩; cases a <;> cases b <;> simp [sumB, pairE]

private lemma pair_compat_eq {R : Type} [CommRing R] {f g : (Bool × Bool → ℤ) →+* R}
    (hfg : f.comp pairRightUnit = g.comp pairLeftUnit) (j : Bool) :
    sumB (fun a ↦ f (pairE a j)) = sumB (fun c ↦ g (pairE j c)) := by
  have h := RingHom.congr_fun hfg (pairA j)
  have hR : pairRightUnit (pairA j) = sumB fun a ↦ pairE a j := by
    funext ⟨a, b⟩; cases a <;> cases b <;> cases j <;> simp [sumB, pairRightUnit, pairA, pairE]
  have hL : pairLeftUnit (pairA j) = sumB fun c ↦ pairE j c := by
    funext ⟨a, b⟩; cases a <;> cases b <;> cases j <;> simp [sumB, pairLeftUnit, pairA, pairE]
  simpa [RingHom.comp_apply, hR, hL, map_sumB] using h

private lemma pair_orth_idem {R : Type} [CommRing R] {f g : (Bool × Bool → ℤ) →+* R}
    (hfg : f.comp pairRightUnit = g.comp pairLeftUnit) (a b : Bool) :
    f (pairE a b) * sumB (fun c ↦ g (pairE b c)) = f (pairE a b) := by
  rw [← pair_compat_eq hfg b, mul_sumB]
  simp only [pairE_hom_mul, Prod.mk.injEq, and_true]
  exact sumB_ite_eq a (fun _ ↦ f (pairE a b))

private lemma pair_orth_idem' {R : Type} [CommRing R] {f g : (Bool × Bool → ℤ) →+* R}
    (hfg : f.comp pairRightUnit = g.comp pairLeftUnit) (b c : Bool) :
    sumB (fun a ↦ f (pairE a b)) * g (pairE b c) = g (pairE b c) := by
  rw [pair_compat_eq hfg b, sumB_mul]
  simp only [pairE_hom_mul, Prod.mk.injEq, true_and]
  cases c <;> simp [sumB]

private def pairDesc {R : Type} [CommRing R] (f g : (Bool × Bool → ℤ) →+* R)
    (hfg : f.comp pairRightUnit = g.comp pairLeftUnit) : (Bool × Bool × Bool → ℤ) →+* R where
  toFun := pairDescFun f g
  map_zero' := by simp [pairDescFun, sumB]
  map_add' x y := by
    simp only [pairDescFun, Pi.add_apply, Int.cast_add, add_mul, sumB_add]
  map_one' := by
    simp only [pairDescFun, Pi.one_apply, Int.cast_one, one_mul]
    simp_rw [← mul_sumB, pair_orth_idem hfg]
    exact pairE_sum_one f
  map_mul' x y := by
    simp only [pairDescFun, Pi.mul_apply, Int.cast_mul]
    simp_rw [sumB_mul, mul_sumB]
    refine sumB_congr fun a ↦ sumB_congr fun b ↦ sumB_congr fun c ↦ ?_
    have hstep : ∀ a' b' c' : Bool,
        (x (a, b, c) : R) * (f (pairE a b) * g (pairE b c)) *
          ((y (a', b', c') : R) * (f (pairE a' b') * g (pairE b' c'))) =
          if a = a' then (if b = b' then (if c = c' then
            (x (a, b, c) : R) * (y (a, b, c) : R) * (f (pairE a b) * g (pairE b c)) else 0)
            else 0) else 0 := by
      intro a' b' c'
      calc (x (a, b, c) : R) * (f (pairE a b) * g (pairE b c)) *
            ((y (a', b', c') : R) * (f (pairE a' b') * g (pairE b' c')))
          = (x (a, b, c) : R) * (y (a', b', c') : R) *
              ((f (pairE a b) * g (pairE b c)) * (f (pairE a' b') * g (pairE b' c'))) := by ring
        _ = _ := by
            rw [pairB_mul]
            by_cases ha : a = a' <;> by_cases hb : b = b' <;> by_cases hc : c = c' <;>
              simp [ha, hb, hc]
    simp_rw [hstep]
    have hc : ∀ a' b' : Bool,
        sumB (fun c' ↦ if a = a' then (if b = b' then (if c = c' then
          (x (a, b, c) : R) * (y (a, b, c) : R) * (f (pairE a b) * g (pairE b c)) else 0)
          else 0) else 0) =
        if a = a' then (if b = b' then
          (x (a, b, c) : R) * (y (a, b, c) : R) * (f (pairE a b) * g (pairE b c)) else 0)
        else 0 := by
      intro a' b'; split_ifs <;> simp [sumB_ite_eq, sumB_zero]
    simp_rw [hc]
    have hb : ∀ a' : Bool,
        sumB (fun b' ↦ if a = a' then (if b = b' then
          (x (a, b, c) : R) * (y (a, b, c) : R) * (f (pairE a b) * g (pairE b c)) else 0)
          else 0) =
        if a = a' then
          (x (a, b, c) : R) * (y (a, b, c) : R) * (f (pairE a b) * g (pairE b c)) else 0 := by
      intro a'; split_ifs <;> simp [sumB_ite_eq, sumB_zero]
    simp_rw [hb]
    exact (sumB_ite_eq a (fun _ ↦ _)).symm

private lemma pairDesc_apply {R : Type} [CommRing R] (f g : (Bool × Bool → ℤ) →+* R)
    (hfg : f.comp pairRightUnit = g.comp pairLeftUnit) (t : Bool × Bool × Bool → ℤ) :
    pairDesc f g hfg t = pairDescFun f g t := rfl

private lemma pairDesc_comp_inl {R : Type} [CommRing R] (f g : (Bool × Bool → ℤ) →+* R)
    (hfg : f.comp pairRightUnit = g.comp pairLeftUnit) :
    (pairDesc f g hfg).comp pairInl = f := by
  refine RingHom.ext fun x ↦ ?_
  have hx := congrArg f (pair_decomp2 x)
  simp only [map_sumB, map_mul, map_intCast] at hx
  rw [RingHom.comp_apply, pairDesc_apply, pairDescFun, hx]
  refine sumB_congr fun a ↦ sumB_congr fun b ↦ ?_
  change sumB (fun c ↦ (x (a, b) : R) * (f (pairE a b) * g (pairE b c))) =
    (x (a, b) : R) * f (pairE a b)
  rw [← mul_sumB, ← mul_sumB, pair_orth_idem hfg]

private lemma pairDesc_comp_inr {R : Type} [CommRing R] (f g : (Bool × Bool → ℤ) →+* R)
    (hfg : f.comp pairRightUnit = g.comp pairLeftUnit) :
    (pairDesc f g hfg).comp pairInr = g := by
  refine RingHom.ext fun x ↦ ?_
  have hx := congrArg g (pair_decomp2 x)
  simp only [map_sumB, map_mul, map_intCast] at hx
  rw [RingHom.comp_apply, pairDesc_apply, pairDescFun, hx, sumB_comm]
  refine sumB_congr fun b ↦ ?_
  rw [sumB_comm]
  refine sumB_congr fun c ↦ ?_
  change sumB (fun a ↦ (x (b, c) : R) * (f (pairE a b) * g (pairE b c))) =
    (x (b, c) : R) * g (pairE b c)
  rw [← mul_sumB, ← sumB_mul, pair_orth_idem' hfg]

private lemma pair_eq_desc {R : Type} [CommRing R] {h : (Bool × Bool × Bool → ℤ) →+* R}
    {f g : (Bool × Bool → ℤ) →+* R} (hfg : f.comp pairRightUnit = g.comp pairLeftUnit)
    (hl : h.comp pairInl = f) (hr : h.comp pairInr = g) : h = pairDesc f g hfg := by
  refine RingHom.ext fun t ↦ ?_
  have ht := congrArg h (pair_decomp t)
  simp only [map_sumB, map_mul, map_intCast] at ht
  have hl' : ∀ x, h (pairInl x) = f x := RingHom.congr_fun hl
  have hr' : ∀ x, h (pairInr x) = g x := RingHom.congr_fun hr
  simp only [hl', hr'] at ht
  exact ht

private lemma pairDescFun_pairCoprod_pairE {R : Type} [CommRing R]
    (f g : (Bool × Bool → ℤ) →+* R) (a c : Bool) :
    pairDescFun f g (pairCoprod (pairE a c)) = sumB fun b ↦ f (pairE a b) * g (pairE b c) := by
  cases a <;> cases c <;> simp [pairDescFun, pairCoprod, pairE, sumB]

/-- The **2-point pair-groupoid Hopf algebroid** `(Bool → ℤ, Bool × Bool → ℤ, Bool × Bool × Bool
→ ℤ)` corepresenting the codiscrete pair groupoid on two points over `ℤ`. -/
def pairGroupoid : CommHopfAlgebroid (Bool → ℤ) (Bool × Bool → ℤ) (Bool × Bool × Bool → ℤ) where
  leftUnit := pairLeftUnit; rightUnit := pairRightUnit; counit := pairCounit
  conjugation := pairConj; inl := pairInl; inr := pairInr; coproduct := pairCoprod
  isPushout := isPushout_of_existsUnique rfl fun f g hfg ↦
    ⟨pairDesc f g hfg, ⟨pairDesc_comp_inl f g hfg, pairDesc_comp_inr f g hfg⟩,
      fun _ ⟨hl, hr⟩ ↦ pair_eq_desc hfg hl hr⟩
  counit_comp_leftUnit := rfl
  counit_comp_rightUnit := rfl
  coproduct_comp_leftUnit := rfl
  coproduct_comp_rightUnit := rfl
  left_counit_coproduct h hl hr := by
    rw [pair_eq_desc rfl hl hr]
    refine RingHom.ext fun x ↦ funext fun ⟨a, b⟩ ↦ ?_
    cases a <;> cases b <;>
      simp [pairDesc_apply, pairDescFun, pairCoprod, pairLeftUnit, pairCounit, pairE, sumB]
  right_counit_coproduct h hl hr := by
    rw [pair_eq_desc rfl hl hr]
    refine RingHom.ext fun x ↦ funext fun ⟨a, b⟩ ↦ ?_
    cases a <;> cases b <;>
      simp [pairDesc_apply, pairDescFun, pairCoprod, pairRightUnit, pairCounit, pairE, sumB]
  conjugation_comp_leftUnit := rfl
  conjugation_comp_rightUnit := rfl
  conjugation_comp_conjugation := rfl
  counit_comp_conjugation := rfl
  left_conjugation_coproduct h hl hr := by
    rw [pair_eq_desc rfl hl hr]
    refine RingHom.ext fun x ↦ funext fun ⟨a, b⟩ ↦ ?_
    cases a <;> cases b <;>
      simp [pairDesc_apply, pairDescFun, pairCoprod, pairConj, pairRightUnit, pairCounit, pairE,
        sumB]
  right_conjugation_coproduct h hl hr := by
    rw [pair_eq_desc rfl hl hr]
    refine RingHom.ext fun x ↦ funext fun ⟨a, b⟩ ↦ ?_
    cases a <;> cases b <;>
      simp [pairDesc_apply, pairDescFun, pairCoprod, pairConj, pairLeftUnit, pairCounit, pairE,
        sumB]
  coassoc γ₁ γ₂ γ₃ h₁₂ h₂₃ h₁₂_₃ h₁_₂₃ h1l h1r h2l h2r h3l h3r h4l h4r := by
    have hc₁₂ : γ₁.comp pairRightUnit = γ₂.comp pairLeftUnit := by
      rw [← h1l, ← h1r, RingHom.comp_assoc, RingHom.comp_assoc]; rfl
    have hc₂₃ : γ₂.comp pairRightUnit = γ₃.comp pairLeftUnit := by
      rw [← h2l, ← h2r, RingHom.comp_assoc, RingHom.comp_assoc]; rfl
    have hc₁₂_₃ : (h₁₂.comp pairCoprod).comp pairRightUnit = γ₃.comp pairLeftUnit := by
      rw [← h3l, ← h3r, RingHom.comp_assoc, RingHom.comp_assoc]; rfl
    have hc₁_₂₃ : γ₁.comp pairRightUnit = (h₂₃.comp pairCoprod).comp pairLeftUnit := by
      rw [← h4l, ← h4r, RingHom.comp_assoc, RingHom.comp_assoc]; rfl
    have hh12 : h₁₂ = pairDesc γ₁ γ₂ hc₁₂ := pair_eq_desc hc₁₂ h1l h1r
    have hh23 : h₂₃ = pairDesc γ₂ γ₃ hc₂₃ := pair_eq_desc hc₂₃ h2l h2r
    rw [pair_eq_desc hc₁₂_₃ h3l h3r, pair_eq_desc hc₁_₂₃ h4l h4r]
    refine RingHom.ext fun x ↦ ?_
    simp only [RingHom.comp_apply, pairDesc_apply, pairDescFun]
    have h12e : ∀ a b, h₁₂ (pairCoprod (pairE a b)) =
        sumB fun d ↦ γ₁ (pairE a d) * γ₂ (pairE d b) := by
      intro a b; rw [hh12]; exact pairDescFun_pairCoprod_pairE γ₁ γ₂ a b
    have h23e : ∀ d c, h₂₃ (pairCoprod (pairE d c)) =
        sumB fun b ↦ γ₂ (pairE d b) * γ₃ (pairE b c) := by
      intro d c; rw [hh23]; exact pairDescFun_pairCoprod_pairE γ₂ γ₃ d c
    simp only [h12e, h23e]
    simp_rw [sumB_mul, mul_sumB, ← mul_assoc]
    refine sumB_congr fun a ↦ ?_
    rw [sumB_congr fun _ ↦ sumB_comm _, sumB_comm]
    refine sumB_congr fun d ↦ ?_
    rw [sumB_comm]
    refine sumB_congr fun c ↦ sumB_congr fun b ↦ ?_
    simp [pairCoprod, mul_assoc]

/-- **Negative witness for `CommHopfAlgebroid.IsInvariantIdeal`**: on the nontrivial 2-point
pair-groupoid Hopf algebroid `CommHopfAlgebroid.pairGroupoid`, the coordinate ideal
`RingHom.ker (Pi.evalRingHom (fun _ : Bool ↦ ℤ) false)` is not invariant. -/
theorem not_isInvariantIdeal_pairGroupoid_ker_fst :
    ¬ pairGroupoid.IsInvariantIdeal
      (RingHom.ker (Pi.evalRingHom (fun _ : Bool ↦ ℤ) false)) := by
  rw [isInvariantIdeal_iff_ker]
  intro hker
  let γ : (Bool × Bool → ℤ) →+* ℤ := Pi.evalRingHom (fun _ : Bool × Bool ↦ ℤ) (false, true)
  have hle : RingHom.ker (Pi.evalRingHom (fun _ : Bool ↦ ℤ) false) ≤
      RingHom.ker (γ.comp pairGroupoid.leftUnit) := le_rfl
  have hR := (hker γ).mp hle
  have hmem : pairA true ∈ RingHom.ker (Pi.evalRingHom (fun _ : Bool ↦ ℤ) false) := by
    simp [pairA]
  have hzero : (γ.comp pairGroupoid.rightUnit) (pairA true) = 0 := hR hmem
  simp [γ, pairGroupoid, pairRightUnit, pairA] at hzero
end PairGroupoidWitness
end CommHopfAlgebroid
