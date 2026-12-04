module

public import PaperLib.GroupTheory.Pushout.Amalgamated
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-!
# Categorical Pushout Squares in Groups and Abelianization

This module connects universal pushout squares of groups (`Group.IsPushoutSquare`) with categorical
commuting and pushout squares in `GrpCat.{u}` and `CommGrpCat.{u}`. It proves the exact equivalence
between `CategoryTheory.CommSq` / `CategoryTheory.IsPushout` in `GrpCat.{u}` and
`MonoidHom.IsCommutingSquare` / `Group.IsPushoutSquare.{u}`, realizes categorical binary pushouts in
`GrpCat.{u}` both via `Monoid.PushoutI` and via free-product amalgamation-relator quotients
`Group.amalgamationRel` to establish `CategoryTheory.Limits.HasPushouts GrpCat.{u}`, and proves
preservation of commuting and universal pushout squares under `Abelianization` and the left adjoint
functor `GrpCat.abelianize`.

## Main declarations

- `GrpCat.commSq_ofHom_iff`, `GrpCat.commSq_iff_isCommutingSquare`,
  `GrpCat.isPushout_ofHom_iff`, `GrpCat.isPushout_iff_isPushoutSquare`,
  `Group.IsPushoutSquare.isPushout_grpCat`: equivalence between categorical commuting/pushout
  squares in `GrpCat.{u}` and `MonoidHom.IsCommutingSquare` / `Group.IsPushoutSquare.{u}`
- `Monoid.PushoutI.isPushout_grpCat`, `Group.isPushout_quotient_amalgamationRel_grpCat`,
  `GrpCat.isPushout_pushoutI`, `GrpCat.isPushout_quotient_amalgamationRel`,
  `GrpCat.instHasPushout`, `GrpCat.instHasPushouts`: realization of binary pushouts in `GrpCat.{u}`
  via `Monoid.PushoutI` and via free-product quotients by `Group.amalgamationRel`, and existence of
  all pushouts in `GrpCat.{u}`
- `MonoidHom.IsCommutingSquare.abelianization`, `Group.IsPushoutSquare.descAbelianization`,
  `Group.IsPushoutSquare.existsUnique_abelianization`,
  `Group.IsPushoutSquare.sup_range_abelianization_eq_top`,
  `Group.IsPushoutSquare.hom_ext_abelianization`: preservation of commuting squares, universal
  commutative-group cocone descent, and subgroup-join generation under `Abelianization`
- `CommGrpCat.commSq_ofHom_iff`, `Group.IsPushoutSquare.isPushout_commGrpCat`,
  `GrpCat.isPushout_abelianize`: categorical pushout squares in `CommGrpCat.{u}` induced by group
  pushout squares and preservation under `GrpCat.abelianize`
-/

@[expose] public section

open CategoryTheory

namespace GrpCat

section CategoricalEquivalence

universe u

/-- Four group homomorphisms $i_1 : G_0 \to^* G_1$, $i_2 : G_0 \to^* G_2$, $j_1 : G_1 \to^* G$, and
$j_2 : G_2 \to^* G$ in universe $u$ form a categorical commuting square in `GrpCat.{u}` if and only
if they form a commuting square in the sense of `MonoidHom.IsCommutingSquare`. -/
@[simp, grind =]
theorem commSq_ofHom_iff {G₀ G₁ G₂ G : Type u} [Group G₀] [Group G₁] [Group G₂] [Group G]
    (i₁ : G₀ →* G₁) (i₂ : G₀ →* G₂) (j₁ : G₁ →* G) (j₂ : G₂ →* G) :
    CategoryTheory.CommSq (GrpCat.ofHom i₁) (GrpCat.ofHom i₂)
      (GrpCat.ofHom j₁) (GrpCat.ofHom j₂) ↔
      i₁.IsCommutingSquare i₂ j₁ j₂ := by
  rw [MonoidHom.isCommutingSquare_iff]
  exact ⟨fun h ↦ congrArg Hom.hom h.w, fun h ↦ ⟨GrpCat.hom_ext h⟩⟩

/-- Four morphisms $f : Z \longrightarrow X$, $g : Z \longrightarrow Y$, $\mathrm{inl} : X
\longrightarrow P$, and $\mathrm{inr} : Y \longrightarrow P$ in `GrpCat.{u}` form a categorical
commuting square if and only if their underlying group homomorphisms form a
`MonoidHom.IsCommutingSquare`. -/
theorem commSq_iff_isCommutingSquare {Z X Y P : GrpCat.{u}}
    (f : Z ⟶ X) (g : Z ⟶ Y) (inl : X ⟶ P) (inr : Y ⟶ P) :
    CategoryTheory.CommSq f g inl inr ↔ f.hom.IsCommutingSquare g.hom inl.hom inr.hom :=
  commSq_ofHom_iff f.hom g.hom inl.hom inr.hom

/-- Four group homomorphisms $i_1 : G_0 \to^* G_1$, $i_2 : G_0 \to^* G_2$, $j_1 : G_1 \to^* G$, and
$j_2 : G_2 \to^* G$ in universe $u$ form a categorical pushout square in `GrpCat.{u}` if and only if
they form a universal pushout square of groups `Group.IsPushoutSquare.{u}` for target groups in
universe $u$. -/
@[simp, grind =]
theorem isPushout_ofHom_iff {G₀ G₁ G₂ G : Type u} [Group G₀] [Group G₁] [Group G₂] [Group G]
    (i₁ : G₀ →* G₁) (i₂ : G₀ →* G₂) (j₁ : G₁ →* G) (j₂ : G₂ →* G) :
    CategoryTheory.IsPushout (GrpCat.ofHom i₁) (GrpCat.ofHom i₂)
      (GrpCat.ofHom j₁) (GrpCat.ofHom j₂) ↔
      Group.IsPushoutSquare.{u} i₁ i₂ j₁ j₂ := by
  rw [Group.isPushoutSquare_iff]
  constructor
  · intro hP
    refine ⟨(commSq_ofHom_iff i₁ i₂ j₁ j₂).mp hP.toCommSq, fun {K} _ f₁ f₂ hf ↦ ?_⟩
    have hw : GrpCat.ofHom i₁ ≫ GrpCat.ofHom f₁ = GrpCat.ofHom i₂ ≫ GrpCat.ofHom f₂ :=
      ((commSq_ofHom_iff i₁ i₂ f₁ f₂).mpr hf).w
    refine ⟨(hP.desc (GrpCat.ofHom f₁) (GrpCat.ofHom f₂) hw).hom,
      ⟨congrArg Hom.hom (hP.inl_desc (GrpCat.ofHom f₁) (GrpCat.ofHom f₂) hw),
        congrArg Hom.hom (hP.inr_desc (GrpCat.ofHom f₁) (GrpCat.ofHom f₂) hw)⟩,
      fun Ψ ⟨hΨ₁, hΨ₂⟩ ↦ congrArg Hom.hom (hP.hom_ext ?_ ?_)⟩
    · exact (GrpCat.hom_ext hΨ₁).trans (hP.inl_desc (GrpCat.ofHom f₁) (GrpCat.ofHom f₂) hw).symm
    · exact (GrpCat.hom_ext hΨ₂).trans (hP.inr_desc (GrpCat.ofHom f₁) (GrpCat.ofHom f₂) hw).symm
  · rintro ⟨hcomm, huniv⟩
    have hsq : Group.IsPushoutSquare.{u} i₁ i₂ j₁ j₂ :=
      (Group.isPushoutSquare_iff i₁ i₂ j₁ j₂).mpr ⟨hcomm, huniv⟩
    have hs (s : CategoryTheory.Limits.PushoutCocone (GrpCat.ofHom i₁) (GrpCat.ofHom i₂)) :
        i₁.IsCommutingSquare i₂ s.inl.hom s.inr.hom :=
      (MonoidHom.isCommutingSquare_iff i₁ i₂ s.inl.hom s.inr.hom).mpr
        (congrArg Hom.hom s.condition)
    exact CategoryTheory.IsPushout.of_isColimit
      (CategoryTheory.Limits.PushoutCocone.IsColimit.mk
        (GrpCat.hom_ext hsq.w)
        (fun s ↦ GrpCat.ofHom (hsq.desc s.inl.hom s.inr.hom (hs s)))
        (fun s ↦ GrpCat.hom_ext (hsq.desc_comp_left s.inl.hom s.inr.hom (hs s)))
        (fun s ↦ GrpCat.hom_ext (hsq.desc_comp_right s.inl.hom s.inr.hom (hs s)))
        (fun s m h₁ h₂ ↦ GrpCat.hom_ext (f := m)
          (hsq.eq_desc_of_comp_eq (hs s) (congrArg Hom.hom h₁) (congrArg Hom.hom h₂))))

/-- Four morphisms $f : Z \longrightarrow X$, $g : Z \longrightarrow Y$, $\mathrm{inl} : X
\longrightarrow P$, and $\mathrm{inr} : Y \longrightarrow P$ in `GrpCat.{u}` form a categorical
pushout square if and only if their underlying group homomorphisms form a universal pushout square
`Group.IsPushoutSquare.{u}`. -/
theorem isPushout_iff_isPushoutSquare {Z X Y P : GrpCat.{u}}
    (f : Z ⟶ X) (g : Z ⟶ Y) (inl : X ⟶ P) (inr : Y ⟶ P) :
    CategoryTheory.IsPushout f g inl inr ↔
      Group.IsPushoutSquare.{u} f.hom g.hom inl.hom inr.hom :=
  isPushout_ofHom_iff f.hom g.hom inl.hom inr.hom

end CategoricalEquivalence

end GrpCat

namespace Group

section GrpCatBridge

universe u

/-- Every universal pushout square of groups $(i_1, i_2, j_1, j_2)$ in universe $u$ forms a
categorical pushout square in `GrpCat.{u}`. -/
theorem IsPushoutSquare.isPushout_grpCat {G₀ G₁ G₂ G : Type u}
    [Group G₀] [Group G₁] [Group G₂] [Group G]
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂) :
    CategoryTheory.IsPushout (GrpCat.ofHom i₁) (GrpCat.ofHom i₂)
      (GrpCat.ofHom j₁) (GrpCat.ofHom j₂) :=
  (GrpCat.isPushout_ofHom_iff i₁ i₂ j₁ j₂).mpr h

/-- For any binary span of groups $(i_1 : G_0 \to^* G_1, i_2 : G_0 \to^* G_2)$ in universe $u$,
quotienting the free product $G_1 * G_2$ by `Group.amalgamationRel i₁ i₂` along
`QuotientGroup.mk'` composed with `Monoid.Coprod.inl` and `Monoid.Coprod.inr` forms a categorical
pushout square in `GrpCat.{u}`. -/
theorem isPushout_quotient_amalgamationRel_grpCat {G₀ G₁ G₂ : Type u}
    [Group G₀] [Group G₁] [Group G₂] (i₁ : G₀ →* G₁) (i₂ : G₀ →* G₂) :
    CategoryTheory.IsPushout (GrpCat.ofHom i₁) (GrpCat.ofHom i₂)
      (GrpCat.ofHom ((QuotientGroup.mk' (Group.amalgamationRel i₁ i₂)).comp Monoid.Coprod.inl))
      (GrpCat.ofHom ((QuotientGroup.mk' (Group.amalgamationRel i₁ i₂)).comp Monoid.Coprod.inr)) :=
  (isPushoutSquare_quotient_amalgamationRel i₁ i₂).isPushout_grpCat

end GrpCatBridge

end Group

namespace Monoid.PushoutI

section GrpCatPushout

universe u

/-- For any `Bool`-indexed span of groups $(\varphi_b : G_0 \to^* G_b)_{b \in \mathrm{Bool}}$ in
universe $u$, the amalgamated pushout `Monoid.PushoutI φ` with canonical inclusions
`Monoid.PushoutI.of false` and `Monoid.PushoutI.of true` forms a categorical pushout square in
`GrpCat.{u}`. -/
theorem isPushout_grpCat {G₀ : Type u} {G : Bool → Type u} [Group G₀] [∀ b, Group (G b)]
    (φ : ∀ b : Bool, G₀ →* G b) :
    CategoryTheory.IsPushout
      (GrpCat.ofHom (φ false))
      (GrpCat.ofHom (φ true))
      (GrpCat.ofHom (Monoid.PushoutI.of (φ := φ) false))
      (GrpCat.ofHom (Monoid.PushoutI.of (φ := φ) true)) := by
  have hcomm :
      (Monoid.PushoutI.of (φ := φ) false).comp (φ false) =
        (Monoid.PushoutI.of (φ := φ) true).comp (φ true) :=
    (Monoid.PushoutI.of_comp_eq_base false).trans (Monoid.PushoutI.of_comp_eq_base true).symm
  let liftHom
      (s : CategoryTheory.Limits.PushoutCocone (GrpCat.ofHom (φ false)) (GrpCat.ofHom (φ true))) :
      Monoid.PushoutI φ →* s.pt :=
    Monoid.PushoutI.lift (Bool.rec s.inl.hom s.inr.hom) (s.inl.hom.comp (φ false))
      (Bool.rec rfl (congrArg GrpCat.Hom.hom s.condition).symm)
  have hlift
      (s : CategoryTheory.Limits.PushoutCocone (GrpCat.ofHom (φ false)) (GrpCat.ofHom (φ true)))
      (b : Bool) : (liftHom s).comp (Monoid.PushoutI.of (φ := φ) b) =
        Bool.rec s.inl.hom s.inr.hom b :=
    MonoidHom.ext fun x ↦ Monoid.PushoutI.lift_of (Bool.rec s.inl.hom s.inr.hom)
      (s.inl.hom.comp (φ false)) (Bool.rec rfl (congrArg GrpCat.Hom.hom s.condition).symm) x
  exact CategoryTheory.IsPushout.of_isColimit
    (CategoryTheory.Limits.PushoutCocone.IsColimit.mk
      (GrpCat.hom_ext hcomm)
      (fun s ↦ GrpCat.ofHom (liftHom s))
      (fun s ↦ GrpCat.hom_ext (hlift s false))
      (fun s ↦ GrpCat.hom_ext (hlift s true))
      (fun s m h₁ h₂ ↦ GrpCat.hom_ext (f := m) <| Monoid.PushoutI.hom_ext_nonempty <|
        Bool.rec ((congrArg GrpCat.Hom.hom h₁).trans (hlift s false).symm)
          ((congrArg GrpCat.Hom.hom h₂).trans (hlift s true).symm)))

end GrpCatPushout

end Monoid.PushoutI

namespace GrpCat

section HasPushouts

universe u

/-- Every span $(f : Z \longrightarrow X, g : Z \longrightarrow Y)$ in `GrpCat.{u}` admits an
explicit categorical pushout square realized by `Monoid.PushoutI`. -/
theorem isPushout_pushoutI {Z X Y : GrpCat.{u}} (f : Z ⟶ X) (g : Z ⟶ Y) :
    CategoryTheory.IsPushout f g
      (GrpCat.ofHom
        (Monoid.PushoutI.of (φ := Bool.rec (motive := fun b ↦ Z →* ↥(cond b Y X)) f.hom g.hom)
          false))
      (GrpCat.ofHom
        (Monoid.PushoutI.of (φ := Bool.rec (motive := fun b ↦ Z →* ↥(cond b Y X)) f.hom g.hom)
          true)) :=
  Monoid.PushoutI.isPushout_grpCat (Bool.rec (motive := fun b ↦ Z →* ↥(cond b Y X)) f.hom g.hom)

/-- Every span $(f : Z \longrightarrow X, g : Z \longrightarrow Y)$ in `GrpCat.{u}` admits an
explicit categorical pushout square realized by quotienting the free product of $X$ and $Y$ by
`Group.amalgamationRel f.hom g.hom`. -/
theorem isPushout_quotient_amalgamationRel {Z X Y : GrpCat.{u}} (f : Z ⟶ X) (g : Z ⟶ Y) :
    CategoryTheory.IsPushout f g
      (GrpCat.ofHom
        ((QuotientGroup.mk' (Group.amalgamationRel f.hom g.hom)).comp Monoid.Coprod.inl))
      (GrpCat.ofHom
        ((QuotientGroup.mk' (Group.amalgamationRel f.hom g.hom)).comp Monoid.Coprod.inr)) :=
  Group.isPushout_quotient_amalgamationRel_grpCat f.hom g.hom

/-- Every span $(f : Z \longrightarrow X, g : Z \longrightarrow Y)$ in `GrpCat.{u}` has a
categorical pushout. -/
instance instHasPushout {Z X Y : GrpCat.{u}} (f : Z ⟶ X) (g : Z ⟶ Y) :
    CategoryTheory.Limits.HasPushout f g :=
  (isPushout_pushoutI f g).hasPushout

/-- The category `GrpCat.{u}` of groups in universe $u$ admits all pushouts. -/
instance instHasPushouts : CategoryTheory.Limits.HasPushouts GrpCat.{u} :=
  CategoryTheory.Limits.hasPushouts_of_hasColimit_span GrpCat.{u}

end HasPushouts

section CategoricalWitnesses

/-- Non-vacuity witness: there exists a nontrivial object in `GrpCat.{0}` carrying a categorical
pushout square of endomorphisms. -/
theorem exists_nontrivial_isPushout :
    ∃ (G : GrpCat.{0}) (_ : Nontrivial G) (f g inl inr : G ⟶ G),
      CategoryTheory.IsPushout f g inl inr := by
  have hZ : Nontrivial (Multiplicative ℤ) :=
    ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩⟩
  exact ⟨GrpCat.of (Multiplicative ℤ), hZ, 𝟙 _, 𝟙 _, 𝟙 _, 𝟙 _,
    (Group.isPushoutSquare_id (Multiplicative ℤ)).isPushout_grpCat⟩

/-- Non-tautology witness: there exists a nontrivial object in `GrpCat.{0}` carrying a commuting
square of endomorphisms that fails to be a categorical pushout square. -/
theorem exists_nontrivial_commSq_not_isPushout :
    ∃ (G : GrpCat.{0}) (_ : Nontrivial G) (f g inl inr : G ⟶ G),
      CategoryTheory.CommSq f g inl inr ∧ ¬ CategoryTheory.IsPushout f g inl inr := by
  have hZ : Nontrivial (Multiplicative ℤ) :=
    ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩⟩
  refine ⟨GrpCat.of (Multiplicative ℤ), hZ, GrpCat.ofHom 1, GrpCat.ofHom 1,
    GrpCat.ofHom (MonoidHom.id _), GrpCat.ofHom (MonoidHom.id _), ?_, ?_⟩
  · rw [commSq_ofHom_iff, MonoidHom.isCommutingSquare_iff]
  · rw [isPushout_ofHom_iff]
    exact Group.not_isPushoutSquare_one_id

end CategoricalWitnesses

end GrpCat

namespace MonoidHom

section Group.Abelianization

variable {G₀ G₁ G₂ G : Type*} [Group G₀] [Group G₁] [Group G₂] [Group G]

/-- Functoriality of `Abelianization.map` preserves commuting squares of group homomorphisms: if
$(i_1, i_2, j_1, j_2)$ commutes, then
$(i_1^{\mathrm{ab}}, i_2^{\mathrm{ab}}, j_1^{\mathrm{ab}}, j_2^{\mathrm{ab}})$ commutes. -/
theorem IsCommutingSquare.abelianization {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂}
    {j₁ : G₁ →* G} {j₂ : G₂ →* G} (h : i₁.IsCommutingSquare i₂ j₁ j₂) :
    (Group.Abelianization.map i₁).IsCommutingSquare (Group.Abelianization.map i₂)
      (Group.Abelianization.map j₁) (Group.Abelianization.map j₂) := by
  rw [isCommutingSquare_iff, Group.Abelianization.map_comp, Group.Abelianization.map_comp, h.w]

end Group.Abelianization

end MonoidHom

namespace Group

section AbelianizationDescent

universe w

variable {G₀ G₁ G₂ G : Type*} [Group G₀] [Group G₁] [Group G₂] [Group G]

/-- Precomposing a commuting cocone out of $(G_1^{\mathrm{ab}}, G_2^{\mathrm{ab}})$ over
$(i_1^{\mathrm{ab}}, i_2^{\mathrm{ab}})$ with the abelianization projections `Abelianization.of`
yields a commuting cocone over $(i_1, i_2)$. -/
theorem isCommutingSquare_comp_abelianization_of {M : Type*} [MulOneClass M]
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂}
    {f₁ : Group.Abelianization G₁ →* M} {f₂ : Group.Abelianization G₂ →* M}
    (hf : (Group.Abelianization.map i₁).IsCommutingSquare (Group.Abelianization.map i₂) f₁ f₂) :
    i₁.IsCommutingSquare i₂ (f₁.comp Group.Abelianization.of) (f₂.comp Group.Abelianization.of)
      := by
  rw [MonoidHom.isCommutingSquare_iff_forall]
  intro x
  simpa only [MonoidHom.comp_apply, ← Group.Abelianization.map_of] using
    hf.apply_eq (Group.Abelianization.of x)

/-- Every universal pushout square of groups induces a commuting square on abelianizations. -/
theorem IsPushoutSquare.isCommutingSquare_abelianization {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂}
    {j₁ : G₁ →* G} {j₂ : G₂ →* G} (h : IsPushoutSquare.{w} i₁ i₂ j₁ j₂) :
    (Group.Abelianization.map i₁).IsCommutingSquare (Group.Abelianization.map i₂)
      (Group.Abelianization.map j₁) (Group.Abelianization.map j₂) :=
  h.isCommutingSquare.abelianization

/-- Induced homomorphism $G^{\mathrm{ab}} \to^* A$ into a commutative group $A$ in universe $w$
descending a commuting cocone $(f_1 : G_1^{\mathrm{ab}} \to^* A, f_2 : G_2^{\mathrm{ab}} \to^* A)$
along the abelianization of a universal pushout square of groups. -/
noncomputable def IsPushoutSquare.descAbelianization {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂}
    {j₁ : G₁ →* G} {j₂ : G₂ →* G} (h : IsPushoutSquare.{w} i₁ i₂ j₁ j₂)
    {A : Type w} [CommGroup A] (f₁ : Group.Abelianization G₁ →* A)
      (f₂ : Group.Abelianization G₂ →* A)
    (hf : (Group.Abelianization.map i₁).IsCommutingSquare (Group.Abelianization.map i₂) f₁ f₂) :
    Group.Abelianization G →* A :=
  Group.Abelianization.lift
    (h.desc (f₁.comp Group.Abelianization.of) (f₂.comp Group.Abelianization.of)
      (isCommutingSquare_comp_abelianization_of hf))

/-- Definitional unfolding of `Group.IsPushoutSquare.descAbelianization` via
`Abelianization.lift` and `Group.IsPushoutSquare.desc`. -/
lemma IsPushoutSquare.descAbelianization_def {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂}
    {j₁ : G₁ →* G} {j₂ : G₂ →* G} (h : IsPushoutSquare.{w} i₁ i₂ j₁ j₂)
    {A : Type w} [CommGroup A] (f₁ : Group.Abelianization G₁ →* A)
      (f₂ : Group.Abelianization G₂ →* A)
    (hf : (Group.Abelianization.map i₁).IsCommutingSquare (Group.Abelianization.map i₂) f₁ f₂) :
    h.descAbelianization f₁ f₂ hf =
      Group.Abelianization.lift
        (h.desc (f₁.comp Group.Abelianization.of) (f₂.comp Group.Abelianization.of)
          (isCommutingSquare_comp_abelianization_of hf)) :=
  rfl

/-- Composing `Group.IsPushoutSquare.descAbelianization` with `Abelianization.map j₁` recovers
the left cocone map `f₁`. -/
@[simp, grind =]
lemma IsPushoutSquare.descAbelianization_comp_left {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂}
    {j₁ : G₁ →* G} {j₂ : G₂ →* G} (h : IsPushoutSquare.{w} i₁ i₂ j₁ j₂)
    {A : Type w} [CommGroup A] (f₁ : Group.Abelianization G₁ →* A)
      (f₂ : Group.Abelianization G₂ →* A)
    (hf : (Group.Abelianization.map i₁).IsCommutingSquare (Group.Abelianization.map i₂) f₁ f₂) :
    (h.descAbelianization f₁ f₂ hf).comp (Group.Abelianization.map j₁) = f₁ := by
  apply Group.Abelianization.hom_ext
  ext x
  simp only [MonoidHom.comp_apply, Group.Abelianization.map_of, descAbelianization_def,
    Group.Abelianization.lift_apply_of, h.desc_apply_left]

/-- Composing `Group.IsPushoutSquare.descAbelianization` with `Abelianization.map j₂` recovers
the right cocone map `f₂`. -/
@[simp, grind =]
lemma IsPushoutSquare.descAbelianization_comp_right {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂}
    {j₁ : G₁ →* G} {j₂ : G₂ →* G} (h : IsPushoutSquare.{w} i₁ i₂ j₁ j₂)
    {A : Type w} [CommGroup A] (f₁ : Group.Abelianization G₁ →* A)
      (f₂ : Group.Abelianization G₂ →* A)
    (hf : (Group.Abelianization.map i₁).IsCommutingSquare (Group.Abelianization.map i₂) f₁ f₂) :
    (h.descAbelianization f₁ f₂ hf).comp (Group.Abelianization.map j₂) = f₂ := by
  apply Group.Abelianization.hom_ext
  ext y
  simp only [MonoidHom.comp_apply, Group.Abelianization.map_of, descAbelianization_def,
    Group.Abelianization.lift_apply_of, h.desc_apply_right]

/-- Evaluating `Group.IsPushoutSquare.descAbelianization` on `Abelianization.map j₁ x` yields
`f₁ x`. -/
@[simp, grind =]
lemma IsPushoutSquare.descAbelianization_apply_left {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂}
    {j₁ : G₁ →* G} {j₂ : G₂ →* G} (h : IsPushoutSquare.{w} i₁ i₂ j₁ j₂)
    {A : Type w} [CommGroup A] (f₁ : Group.Abelianization G₁ →* A)
      (f₂ : Group.Abelianization G₂ →* A)
    (hf : (Group.Abelianization.map i₁).IsCommutingSquare (Group.Abelianization.map i₂) f₁ f₂)
    (x : Group.Abelianization G₁) :
    h.descAbelianization f₁ f₂ hf (Group.Abelianization.map j₁ x) = f₁ x :=
  DFunLike.congr_fun (h.descAbelianization_comp_left f₁ f₂ hf) x

/-- Evaluating `Group.IsPushoutSquare.descAbelianization` on `Abelianization.map j₂ y` yields
`f₂ y`. -/
@[simp, grind =]
lemma IsPushoutSquare.descAbelianization_apply_right {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂}
    {j₁ : G₁ →* G} {j₂ : G₂ →* G} (h : IsPushoutSquare.{w} i₁ i₂ j₁ j₂)
    {A : Type w} [CommGroup A] (f₁ : Group.Abelianization G₁ →* A)
      (f₂ : Group.Abelianization G₂ →* A)
    (hf : (Group.Abelianization.map i₁).IsCommutingSquare (Group.Abelianization.map i₂) f₁ f₂)
    (y : Group.Abelianization G₂) :
    h.descAbelianization f₁ f₂ hf (Group.Abelianization.map j₂ y) = f₂ y :=
  DFunLike.congr_fun (h.descAbelianization_comp_right f₁ f₂ hf) y

/-- Uniqueness characterization of `Group.IsPushoutSquare.descAbelianization`: any group
homomorphism $\Phi : G^{\mathrm{ab}} \to^* A$ into a commutative group $A$ restricting to
$(f_1, f_2)$ along $(j_1^{\mathrm{ab}}, j_2^{\mathrm{ab}})$ equals
`h.descAbelianization f₁ f₂ hf`. -/
theorem IsPushoutSquare.eq_descAbelianization_of_comp_eq {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂}
    {j₁ : G₁ →* G} {j₂ : G₂ →* G} (h : IsPushoutSquare.{w} i₁ i₂ j₁ j₂)
    {A : Type w} [CommGroup A] {f₁ : Group.Abelianization G₁ →* A}
      {f₂ : Group.Abelianization G₂ →* A}
    (hf : (Group.Abelianization.map i₁).IsCommutingSquare (Group.Abelianization.map i₂) f₁ f₂)
    {Φ : Group.Abelianization G →* A}
    (hΦ₁ : Φ.comp (Group.Abelianization.map j₁) = f₁)
    (hΦ₂ : Φ.comp (Group.Abelianization.map j₂) = f₂) :
    Φ = h.descAbelianization f₁ f₂ hf := by
  apply Group.Abelianization.hom_ext
  have h₁ : (Φ.comp Group.Abelianization.of).comp j₁ = f₁.comp Group.Abelianization.of := by
    ext x
    simpa only [MonoidHom.comp_apply, ← Group.Abelianization.map_of] using
      DFunLike.congr_fun hΦ₁ (Group.Abelianization.of x)
  have h₂ : (Φ.comp Group.Abelianization.of).comp j₂ = f₂.comp Group.Abelianization.of := by
    ext y
    simpa only [MonoidHom.comp_apply, ← Group.Abelianization.map_of] using
      DFunLike.congr_fun hΦ₂ (Group.Abelianization.of y)
  have hdesc := h.eq_desc_of_comp_eq (isCommutingSquare_comp_abelianization_of hf) h₁ h₂
  ext g
  simpa only [MonoidHom.comp_apply, descAbelianization_def,
    Group.Abelianization.lift_apply_of] using
    DFunLike.congr_fun hdesc g

/-- Universal cocone factorization of the abelianized pushout square into any commutative target
group $A$ in universe $w$: every commuting cocone $(f_1 : G_1^{\mathrm{ab}} \to^* A,
f_2 : G_2^{\mathrm{ab}} \to^* A)$ factors uniquely through
$(j_1^{\mathrm{ab}}, j_2^{\mathrm{ab}})$. -/
theorem IsPushoutSquare.existsUnique_abelianization {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂}
    {j₁ : G₁ →* G} {j₂ : G₂ →* G} (h : IsPushoutSquare.{w} i₁ i₂ j₁ j₂)
    {A : Type w} [CommGroup A] (f₁ : Group.Abelianization G₁ →* A)
      (f₂ : Group.Abelianization G₂ →* A)
    (hf : (Group.Abelianization.map i₁).IsCommutingSquare (Group.Abelianization.map i₂) f₁ f₂) :
    ∃! Φ : Group.Abelianization G →* A,
      Φ.comp (Group.Abelianization.map j₁) = f₁ ∧ Φ.comp (Group.Abelianization.map j₂) = f₂ :=
  ⟨h.descAbelianization f₁ f₂ hf,
    ⟨h.descAbelianization_comp_left f₁ f₂ hf, h.descAbelianization_comp_right f₁ f₂ hf⟩,
    fun _ ⟨h₁, h₂⟩ ↦ h.eq_descAbelianization_of_comp_eq hf h₁ h₂⟩

end AbelianizationDescent

section AbelianizationGeneration

universe u

variable {G₀ G₁ G₂ : Type*} {G : Type u} [Group G₀] [Group G₁] [Group G₂] [Group G]

/-- Descending the canonical abelianized cocone $(j_1^{\mathrm{ab}}, j_2^{\mathrm{ab}})$ along
itself yields the identity homomorphism on $G^{\mathrm{ab}}$. -/
@[simp, grind =]
lemma IsPushoutSquare.descAbelianization_self {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂}
    {j₁ : G₁ →* G} {j₂ : G₂ →* G} (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂) :
    h.descAbelianization (Group.Abelianization.map j₁) (Group.Abelianization.map j₂)
      h.isCommutingSquare_abelianization = MonoidHom.id (Group.Abelianization G) :=
  (h.eq_descAbelianization_of_comp_eq h.isCommutingSquare_abelianization
    (MonoidHom.id_comp _) (MonoidHom.id_comp _)).symm

/-- For every universal pushout square of groups $(i_1, i_2, j_1, j_2)$ (at the universe $u$ of the
apex group $G$), the images of $j_1^{\mathrm{ab}}$ and $j_2^{\mathrm{ab}}$ generate
$G^{\mathrm{ab}}$: $(j_1^{\mathrm{ab}}).\mathrm{range} \sqcup (j_2^{\mathrm{ab}}).\mathrm{range} =
\top$. -/
theorem IsPushoutSquare.sup_range_abelianization_eq_top {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂}
    {j₁ : G₁ →* G} {j₂ : G₂ →* G} (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂) :
    (Group.Abelianization.map j₁).range ⊔ (Group.Abelianization.map j₂).range = ⊤ := by
  let S : Subgroup (Group.Abelianization G) :=
    (Group.Abelianization.map j₁).range ⊔ (Group.Abelianization.map j₂).range
  let q : Group.Abelianization G →* Group.Abelianization G ⧸ S := QuotientGroup.mk' S
  have hq₁ : q.comp (Group.Abelianization.map j₁) = 1 :=
    MonoidHom.ext fun x ↦ (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_sup_left ⟨x, rfl⟩)
  have hq₂ : q.comp (Group.Abelianization.map j₂) = 1 :=
    MonoidHom.ext fun y ↦ (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_sup_right ⟨y, rfl⟩)
  have h1 : (Group.Abelianization.map i₁).IsCommutingSquare (Group.Abelianization.map i₂)
      (1 : Group.Abelianization G₁ →* Group.Abelianization G ⧸ S)
      (1 : Group.Abelianization G₂ →* Group.Abelianization G ⧸ S) := by
    rw [MonoidHom.isCommutingSquare_iff_forall]
    exact fun _ ↦ rfl
  have hq : q = 1 :=
    (h.eq_descAbelianization_of_comp_eq h1 hq₁ hq₂).trans
      (h.eq_descAbelianization_of_comp_eq h1
        (MonoidHom.one_comp _) (MonoidHom.one_comp _)).symm
  rw [eq_top_iff]
  intro z _
  exact (QuotientGroup.eq_one_iff z).mp (DFunLike.congr_fun hq z)

/-- Universe-independent epimorphic uniqueness out of $G^{\mathrm{ab}}$ for a universal pushout
square of groups: any two monoid homomorphisms $\Phi, \Psi : G^{\mathrm{ab}} \to^* M$ into an
arbitrary monoid $M$ agreeing along $j_1^{\mathrm{ab}}$ and $j_2^{\mathrm{ab}}$ are equal. -/
theorem IsPushoutSquare.hom_ext_abelianization {M : Type*} [Monoid M]
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂) {Φ Ψ : Group.Abelianization G →* M}
    (h₁ : Φ.comp (Group.Abelianization.map j₁) = Ψ.comp (Group.Abelianization.map j₁))
    (h₂ : Φ.comp (Group.Abelianization.map j₂) = Ψ.comp (Group.Abelianization.map j₂)) :
    Φ = Ψ :=
  MonoidHom.ext_of_sup_range_eq_top h.sup_range_abelianization_eq_top h₁ h₂

end AbelianizationGeneration

end Group

namespace CommGrpCat

section CommSqBridge

universe u

/-- Four homomorphisms between commutative groups in universe $u$ form a categorical commuting
square in `CommGrpCat.{u}` if and only if they form a `MonoidHom.IsCommutingSquare`. -/
@[simp, grind =]
theorem commSq_ofHom_iff {A₀ A₁ A₂ A : Type u}
    [CommGroup A₀] [CommGroup A₁] [CommGroup A₂] [CommGroup A]
    (i₁ : A₀ →* A₁) (i₂ : A₀ →* A₂) (j₁ : A₁ →* A) (j₂ : A₂ →* A) :
    CategoryTheory.CommSq (CommGrpCat.ofHom i₁) (CommGrpCat.ofHom i₂)
      (CommGrpCat.ofHom j₁) (CommGrpCat.ofHom j₂) ↔
      i₁.IsCommutingSquare i₂ j₁ j₂ := by
  rw [MonoidHom.isCommutingSquare_iff]
  exact ⟨fun h ↦ congrArg Hom.hom h.w, fun h ↦ ⟨CommGrpCat.hom_ext h⟩⟩

/-- Four morphisms in `CommGrpCat.{u}` form a categorical commuting square if and only if their
underlying homomorphisms form a `MonoidHom.IsCommutingSquare`. -/
theorem commSq_iff_isCommutingSquare {Z X Y P : CommGrpCat.{u}}
    (f : Z ⟶ X) (g : Z ⟶ Y) (inl : X ⟶ P) (inr : Y ⟶ P) :
    CategoryTheory.CommSq f g inl inr ↔ f.hom.IsCommutingSquare g.hom inl.hom inr.hom :=
  commSq_ofHom_iff f.hom g.hom inl.hom inr.hom

end CommSqBridge

end CommGrpCat

namespace Group

section CommGrpCatBridge

universe u

/-- When $G_0, G_1, G_2, G$ lie in a common universe $u$, the abelianization of any universal
pushout square $(i_1, i_2, j_1, j_2)$ of groups forms a categorical pushout square in
`CommGrpCat.{u}`. -/
theorem IsPushoutSquare.isPushout_commGrpCat {G₀ G₁ G₂ G : Type u}
    [Group G₀] [Group G₁] [Group G₂] [Group G]
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂) :
    CategoryTheory.IsPushout
      (CommGrpCat.ofHom (Group.Abelianization.map i₁))
      (CommGrpCat.ofHom (Group.Abelianization.map i₂))
      (CommGrpCat.ofHom (Group.Abelianization.map j₁))
      (CommGrpCat.ofHom (Group.Abelianization.map j₂)) := by
  have hs (s : CategoryTheory.Limits.PushoutCocone
      (CommGrpCat.ofHom (Group.Abelianization.map i₁))
      (CommGrpCat.ofHom (Group.Abelianization.map i₂))) :
      (Group.Abelianization.map i₁).IsCommutingSquare (Group.Abelianization.map i₂)
        s.inl.hom s.inr.hom :=
    (MonoidHom.isCommutingSquare_iff _ _ s.inl.hom s.inr.hom).mpr
      (congrArg CommGrpCat.Hom.hom s.condition)
  exact CategoryTheory.IsPushout.of_isColimit
    (CategoryTheory.Limits.PushoutCocone.IsColimit.mk
      (CommGrpCat.hom_ext h.isCommutingSquare_abelianization.w)
      (fun s ↦ CommGrpCat.ofHom (h.descAbelianization s.inl.hom s.inr.hom (hs s)))
      (fun s ↦ CommGrpCat.hom_ext (h.descAbelianization_comp_left s.inl.hom s.inr.hom (hs s)))
      (fun s ↦ CommGrpCat.hom_ext (h.descAbelianization_comp_right s.inl.hom s.inr.hom (hs s)))
      (fun s m h₁ h₂ ↦ CommGrpCat.hom_ext (f := m)
        (h.eq_descAbelianization_of_comp_eq (hs s)
          (congrArg CommGrpCat.Hom.hom h₁) (congrArg CommGrpCat.Hom.hom h₂))))

/-- Non-vacuity witness: there exists a group with nontrivial abelianization carrying a universal
pushout square whose abelianization forms a categorical pushout square in `CommGrpCat.{0}`. -/
theorem exists_nontrivial_isPushout_commGrpCat :
    ∃ (G : Type) (_ : Group G) (_ : Nontrivial (Group.Abelianization G)) (i₁ i₂ j₁ j₂ : G →* G),
      IsPushoutSquare.{0} i₁ i₂ j₁ j₂ ∧
        CategoryTheory.IsPushout
          (CommGrpCat.ofHom (Group.Abelianization.map i₁))
          (CommGrpCat.ofHom (Group.Abelianization.map i₂))
          (CommGrpCat.ofHom (Group.Abelianization.map j₁))
          (CommGrpCat.ofHom (Group.Abelianization.map j₂)) := by
  have hZ : Nontrivial (Group.Abelianization (Multiplicative ℤ)) := by
    refine ⟨⟨Group.Abelianization.of (Multiplicative.ofAdd 0),
      Group.Abelianization.of (Multiplicative.ofAdd 1), fun h ↦ ?_⟩⟩
    have h01 : Multiplicative.ofAdd (0 : ℤ) = Multiplicative.ofAdd 1 :=
      congrArg (Group.Abelianization.lift (MonoidHom.id (Multiplicative ℤ))) h
    exact (by decide : Multiplicative.ofAdd (0 : ℤ) ≠ Multiplicative.ofAdd 1) h01
  have hid := isPushoutSquare_id.{0} (Multiplicative ℤ)
  exact ⟨Multiplicative ℤ, inferInstance, hZ,
    MonoidHom.id _, MonoidHom.id _, MonoidHom.id _, MonoidHom.id _,
    hid, hid.isPushout_commGrpCat⟩

end CommGrpCatBridge

end Group

namespace GrpCat

section AbelianizePushout

universe u

/-- The abelianization functor `GrpCat.abelianize : GrpCat.{u} ⥤ CommGrpCat.{u}` sends every
categorical pushout square in `GrpCat.{u}` to a categorical pushout square in `CommGrpCat.{u}`. -/
theorem isPushout_abelianize {Z X Y P : GrpCat.{u}}
    {f : Z ⟶ X} {g : Z ⟶ Y} {inl : X ⟶ P} {inr : Y ⟶ P}
    (h : CategoryTheory.IsPushout f g inl inr) :
    CategoryTheory.IsPushout
      (GrpCat.abelianize.map f) (GrpCat.abelianize.map g)
      (GrpCat.abelianize.map inl) (GrpCat.abelianize.map inr) :=
  ((isPushout_iff_isPushoutSquare f g inl inr).mp h).isPushout_commGrpCat

end AbelianizePushout

end GrpCat
