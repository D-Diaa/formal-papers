module

public import PaperLib.CategoryTheory.RegularCategory.RegularQuotient

/-!
# Internal Reflexive Graphs and Internal Groupoids in Mal'tsev Categories

Internal reflexive graphs, discrete fibrations, internal groupoids (`IsInternalGroupoid`),
uniqueness of internal composition and inversion in Bourn-protomodular categories, internal
groupoid structure on internal equivalence relations, Gran's regular quotient closure theorem,
and positive and Eckmann--Hilton negative examples in `GrpCat.{0}`.

## Main declarations
- `CategoryTheory.InternalReflGraph`, `CategoryTheory.InternalReflGraph.Hom`,
  `CategoryTheory.InternalReflGraph.instCategory`
- `CategoryTheory.InternalReflGraph.ofReflexivePair`,
  `CategoryTheory.InternalReflGraph.Hom.IsDiscreteFibration`
- `CategoryTheory.InternalReflGraph.IsInternalGroupoid`,
  `CategoryTheory.IsInternalEqRel.isInternalGroupoid`
- `CategoryTheory.InternalReflGraph.bourn_isIso_of_mono_of_fac`,
  `CategoryTheory.InternalReflGraph.bourn_isIso_of_mono_units`,
  `CategoryTheory.InternalReflGraph.bourn_units_hom_ext`
- `CategoryTheory.InternalReflGraph.IsInternalGroupoid.comp_unique`,
  `CategoryTheory.InternalReflGraph.IsInternalGroupoid.inv_unique`,
  `CategoryTheory.InternalReflGraph.IsInternalGroupoid.of_regularEpi_hom`
- `CategoryTheory.exists_nontrivial_isInternalGroupoid`,
  `CategoryTheory.exists_nontrivial_not_isInternalGroupoid`
-/

@[expose] public section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits

namespace CategoryTheory
universe v u

attribute [local simp] pullback.lift_fst pullback.lift_snd pullback.lift_fst_assoc
  pullback.lift_snd_assoc equalizer.lift_ι equalizer.lift_ι_assoc

variable (C : Type u) [Category.{v} C]

/-- An internal reflexive graph `G₁ ⇉ G₀` in `C` with domain `d`, codomain `c`, and common
reflexivity section `e : G₀ ⟶ G₁` satisfying `e ≫ d = 𝟙 G₀` and `e ≫ c = 𝟙 G₀`. -/
@[ext]
structure InternalReflGraph where
  /-- The object of arrows (morphisms) $G_1$. -/
  G₁ : C
  /-- The object of vertices (objects) $G_0$. -/
  G₀ : C
  /-- The domain (first projection) morphism $d : G_1 \to G_0$. -/
  d : G₁ ⟶ G₀
  /-- The codomain (second projection) morphism $c : G_1 \to G_0$. -/
  c : G₁ ⟶ G₀
  /-- The common reflexivity (identity) section $e : G_0 \to G_1$. -/
  e : G₀ ⟶ G₁
  /-- Left splitting identity `e ≫ d = 𝟙 G₀`. -/
  ed : e ≫ d = 𝟙 G₀ := by cat_disch
  /-- Right splitting identity `e ≫ c = 𝟙 G₀`. -/
  ec : e ≫ c = 𝟙 G₀ := by cat_disch

attribute [reassoc (attr := simp)] InternalReflGraph.ed InternalReflGraph.ec

variable {C}
namespace InternalReflGraph

/-- Construct an internal reflexive graph from a reflexive parallel pair `(d, c : G₁ ⟶ G₀)`. -/
@[simps]
def ofReflexivePair {G₁ G₀ : C} (d c : G₁ ⟶ G₀) (e : G₀ ⟶ G₁)
    (ed : e ≫ d = 𝟙 G₀ := by cat_disch) (ec : e ≫ c = 𝟙 G₀ := by cat_disch) :
    InternalReflGraph C := ⟨G₁, G₀, d, c, e, ed, ec⟩

/-- Definitional unfolding of `CategoryTheory.InternalReflGraph.ofReflexivePair`. -/
lemma ofReflexivePair_def {G₁ G₀ : C} (d c : G₁ ⟶ G₀) (e : G₀ ⟶ G₁)
    (ed : e ≫ d = 𝟙 G₀) (ec : e ≫ c = 𝟙 G₀) :
    ofReflexivePair d c e ed ec = ⟨G₁, G₀, d, c, e, ed, ec⟩ := rfl

/-- A morphism `φ : G ⟶ H` of internal reflexive graphs consists of `φ₁ : G.G₁ ⟶ H.G₁` and
`φ₀ : G.G₀ ⟶ H.G₀` commuting with `d`, `c`, and `e`. -/
@[ext]
structure Hom (G H : InternalReflGraph C) where
  /-- The arrow-level component $\varphi_1 : G_1 \to H_1$. -/
  φ₁ : G.G₁ ⟶ H.G₁
  /-- The vertex-level component $\varphi_0 : G_0 \to H_0$. -/
  φ₀ : G.G₀ ⟶ H.G₀
  /-- Commutativity with domain morphisms: `φ₁ ≫ H.d = G.d ≫ φ₀`. -/
  comm_d : φ₁ ≫ H.d = G.d ≫ φ₀ := by cat_disch
  /-- Commutativity with codomain morphisms: `φ₁ ≫ H.c = G.c ≫ φ₀`. -/
  comm_c : φ₁ ≫ H.c = G.c ≫ φ₀ := by cat_disch
  /-- Commutativity with reflexivity sections: `G.e ≫ φ₁ = φ₀ ≫ H.e`. -/
  comm_e : G.e ≫ φ₁ = φ₀ ≫ H.e := by cat_disch

attribute [reassoc (attr := simp)] Hom.comm_d Hom.comm_c Hom.comm_e

variable (C) in
/-- Internal reflexive graphs in `C` form a category. -/
@[simps]
instance instCategory : Category (InternalReflGraph C) where
  Hom := Hom
  id G := ⟨𝟙 G.G₁, 𝟙 G.G₀, by simp, by simp, by simp⟩
  comp φ ψ := ⟨φ.φ₁ ≫ ψ.φ₁, φ.φ₀ ≫ ψ.φ₀, by simp, by simp, by simp⟩

/-- Two morphisms of internal reflexive graphs are equal when `φ₁` and `φ₀` agree. -/
@[ext]
lemma hom_ext {G H : InternalReflGraph C} {φ ψ : G ⟶ H} (h₁ : φ.φ₁ = ψ.φ₁) (h₀ : φ.φ₀ = ψ.φ₀) :
    φ = ψ := Hom.ext h₁ h₀

/-- A morphism `φ : G ⟶ H` of internal reflexive graphs is a discrete fibration when the domain
commutativity square `φ.φ₁ ≫ H.d = G.d ≫ φ.φ₀` is a pullback square in `C`. -/
def Hom.IsDiscreteFibration {G H : InternalReflGraph C} (φ : G ⟶ H) : Prop :=
  IsPullback φ.φ₁ G.d H.d φ.φ₀

/-- Definitional characterization of `CategoryTheory.InternalReflGraph.Hom.IsDiscreteFibration`. -/
@[simp, grind =]
lemma Hom.isDiscreteFibration_iff {G H : InternalReflGraph C} (φ : G ⟶ H) :
    φ.IsDiscreteFibration ↔ IsPullback φ.φ₁ G.d H.d φ.φ₀ := Iff.rfl

section IsInternalGroupoid
variable [HasPullbacks C]

/-- Left unit section `G₁ ⟶ pullback G.c G.d` sending `f` to `(e(d(f)), f)`. -/
noncomputable def unitLeft (G : InternalReflGraph C) : G.G₁ ⟶ pullback G.c G.d :=
  pullback.lift (G.d ≫ G.e) (𝟙 G.G₁) (by simp)

/-- Definitional unfolding of `CategoryTheory.InternalReflGraph.unitLeft`. -/
lemma unitLeft_def (G : InternalReflGraph C) :
    G.unitLeft = pullback.lift (G.d ≫ G.e) (𝟙 G.G₁) (by simp) := rfl

@[reassoc (attr := simp), grind =] lemma unitLeft_fst (G : InternalReflGraph C) :
    G.unitLeft ≫ pullback.fst G.c G.d = G.d ≫ G.e := pullback.lift_fst _ _ _

@[reassoc (attr := simp), grind =] lemma unitLeft_snd (G : InternalReflGraph C) :
    G.unitLeft ≫ pullback.snd G.c G.d = 𝟙 G.G₁ := pullback.lift_snd _ _ _

/-- Right unit section `G₁ ⟶ pullback G.c G.d` sending `f` to `(f, e(c(f)))`. -/
noncomputable def unitRight (G : InternalReflGraph C) : G.G₁ ⟶ pullback G.c G.d :=
  pullback.lift (𝟙 G.G₁) (G.c ≫ G.e) (by simp)

/-- Definitional unfolding of `CategoryTheory.InternalReflGraph.unitRight`. -/
lemma unitRight_def (G : InternalReflGraph C) :
    G.unitRight = pullback.lift (𝟙 G.G₁) (G.c ≫ G.e) (by simp) := rfl

@[reassoc (attr := simp), grind =] lemma unitRight_fst (G : InternalReflGraph C) :
    G.unitRight ≫ pullback.fst G.c G.d = 𝟙 G.G₁ := pullback.lift_fst _ _ _

@[reassoc (attr := simp), grind =] lemma unitRight_snd (G : InternalReflGraph C) :
    G.unitRight ≫ pullback.snd G.c G.d = G.c ≫ G.e := pullback.lift_snd _ _ _

private noncomputable def map₂ {G H : InternalReflGraph C} (φ : G ⟶ H) :
    pullback G.c G.d ⟶ pullback H.c H.d :=
  pullback.lift (pullback.fst G.c G.d ≫ φ.φ₁) (pullback.snd G.c G.d ≫ φ.φ₁)
    (by rw [assoc, φ.comm_c, ← assoc, pullback.condition, assoc, ← φ.comm_d, assoc])

@[reassoc (attr := simp)] private lemma map₂_fst {G H : InternalReflGraph C} (φ : G ⟶ H) :
    map₂ φ ≫ pullback.fst H.c H.d = pullback.fst G.c G.d ≫ φ.φ₁ := pullback.lift_fst _ _ _

@[reassoc (attr := simp)] private lemma map₂_snd {G H : InternalReflGraph C} (φ : G ⟶ H) :
    map₂ φ ≫ pullback.snd H.c H.d = pullback.snd G.c G.d ≫ φ.φ₁ := pullback.lift_snd _ _ _

@[reassoc (attr := simp)] private lemma unitLeft_map₂ {G H : InternalReflGraph C} (φ : G ⟶ H) :
    G.unitLeft ≫ map₂ φ = φ.φ₁ ≫ H.unitLeft :=
  pullback.hom_ext (by simp [unitLeft_def]) (by simp [unitLeft_def])

@[reassoc (attr := simp)] private lemma unitRight_map₂ {G H : InternalReflGraph C} (φ : G ⟶ H) :
    G.unitRight ≫ map₂ φ = φ.φ₁ ≫ H.unitRight :=
  pullback.hom_ext (by simp [unitRight_def]) (by simp [unitRight_def])

private noncomputable def map₃ {G H : InternalReflGraph C} (φ : G ⟶ H) :
    pullback (pullback.snd G.c G.d ≫ G.c) G.d ⟶ pullback (pullback.snd H.c H.d ≫ H.c) H.d :=
  pullback.lift (pullback.fst (pullback.snd G.c G.d ≫ G.c) G.d ≫ map₂ φ)
    (pullback.snd (pullback.snd G.c G.d ≫ G.c) G.d ≫ φ.φ₁)
    (by simpa only [assoc, map₂_snd_assoc, φ.comm_c, φ.comm_d] using
      pullback.condition (f := pullback.snd G.c G.d ≫ G.c) (g := G.d) =≫ φ.φ₀)

@[reassoc (attr := simp)] private lemma map₃_fst {G H : InternalReflGraph C} (φ : G ⟶ H) :
    map₃ φ ≫ pullback.fst (pullback.snd H.c H.d ≫ H.c) H.d =
      pullback.fst (pullback.snd G.c G.d ≫ G.c) G.d ≫ map₂ φ := pullback.lift_fst _ _ _

@[reassoc (attr := simp)] private lemma map₃_snd {G H : InternalReflGraph C} (φ : G ⟶ H) :
    map₃ φ ≫ pullback.snd (pullback.snd H.c H.d ≫ H.c) H.d =
      pullback.snd (pullback.snd G.c G.d ≫ G.c) G.d ≫ φ.φ₁ := pullback.lift_snd _ _ _

/-- Associativity rebracketing on composable triples `(f, g, h) ↦ (m(f, g), h)`. -/
noncomputable abbrev assocLeft (G : InternalReflGraph C) (m : pullback G.c G.d ⟶ G.G₁)
    (hm_c : m ≫ G.c = pullback.snd G.c G.d ≫ G.c) :
    pullback (pullback.snd G.c G.d ≫ G.c) G.d ⟶ pullback G.c G.d :=
  pullback.lift (pullback.fst (pullback.snd G.c G.d ≫ G.c) G.d ≫ m)
    (pullback.snd (pullback.snd G.c G.d ≫ G.c) G.d) (by rw [assoc, hm_c, pullback.condition])

/-- Associativity rebracketing on composable triples `(f, g, h) ↦ (f, m(g, h))`. -/
noncomputable abbrev assocRight (G : InternalReflGraph C) (m : pullback G.c G.d ⟶ G.G₁)
    (hm_d : m ≫ G.d = pullback.fst G.c G.d ≫ G.d) :
    pullback (pullback.snd G.c G.d ≫ G.c) G.d ⟶ pullback G.c G.d :=
  pullback.lift (pullback.fst (pullback.snd G.c G.d ≫ G.c) G.d ≫ pullback.fst G.c G.d)
    (pullback.lift (pullback.fst (pullback.snd G.c G.d ≫ G.c) G.d ≫ pullback.snd G.c G.d)
      (pullback.snd (pullback.snd G.c G.d ≫ G.c) G.d)
      (by simpa only [assoc] using
        pullback.condition (f := pullback.snd G.c G.d ≫ G.c) (g := G.d)) ≫ m)
    (by simp [hm_d, pullback.condition])

/-- An internal reflexive graph `G` in a category with pullbacks is an internal groupoid if there
exist an internal composition `m : pullback G.c G.d ⟶ G.G₁` and inversion `inv : G.G₁ ⟶ G.G₁`
satisfying source/target, left/right unit, associativity, and left/right inverse laws. -/
def IsInternalGroupoid (G : InternalReflGraph C) : Prop :=
  ∃ (m : pullback G.c G.d ⟶ G.G₁) (inv : G.G₁ ⟶ G.G₁)
    (hm_d : m ≫ G.d = pullback.fst G.c G.d ≫ G.d) (hm_c : m ≫ G.c = pullback.snd G.c G.d ≫ G.c)
    (hinv_d : inv ≫ G.d = G.c) (hinv_c : inv ≫ G.c = G.d),
    G.unitLeft ≫ m = 𝟙 G.G₁ ∧ G.unitRight ≫ m = 𝟙 G.G₁ ∧
    G.assocLeft m hm_c ≫ m = G.assocRight m hm_d ≫ m ∧
    pullback.lift inv (𝟙 G.G₁) (by rw [hinv_c, id_comp]) ≫ m = G.c ≫ G.e ∧
    pullback.lift (𝟙 G.G₁) inv (by rw [id_comp, hinv_d]) ≫ m = G.d ≫ G.e

/-- Definitional characterization of `CategoryTheory.InternalReflGraph.IsInternalGroupoid`. -/
lemma isInternalGroupoid_iff (G : InternalReflGraph C) :
    G.IsInternalGroupoid ↔
      ∃ (m : pullback G.c G.d ⟶ G.G₁) (inv : G.G₁ ⟶ G.G₁)
        (hm_d : m ≫ G.d = pullback.fst G.c G.d ≫ G.d)
        (hm_c : m ≫ G.c = pullback.snd G.c G.d ≫ G.c)
        (hinv_d : inv ≫ G.d = G.c) (hinv_c : inv ≫ G.c = G.d),
        G.unitLeft ≫ m = 𝟙 G.G₁ ∧ G.unitRight ≫ m = 𝟙 G.G₁ ∧
        G.assocLeft m hm_c ≫ m = G.assocRight m hm_d ≫ m ∧
        pullback.lift inv (𝟙 G.G₁) (by rw [hinv_c, id_comp]) ≫ m = G.c ≫ G.e ∧
        pullback.lift (𝟙 G.G₁) inv (by rw [id_comp, hinv_d]) ≫ m = G.d ≫ G.e := Iff.rfl

end IsInternalGroupoid
end InternalReflGraph

/-- Every internal equivalence relation `(d, c : G₁ ⟶ G₀)` with reflexivity witness `e` forms an
internal groupoid on `InternalReflGraph.ofReflexivePair d c e ed ec`. -/
theorem IsInternalEqRel.isInternalGroupoid [HasPullbacks C] {G₁ G₀ : C} {d c : G₁ ⟶ G₀}
    (hr : IsInternalEqRel d c) (e : G₀ ⟶ G₁) (ed : e ≫ d = 𝟙 G₀) (ec : e ≫ c = 𝟙 G₀) :
    (InternalReflGraph.ofReflexivePair d c e ed ec).IsInternalGroupoid := by
  let G := InternalReflGraph.ofReflexivePair d c e ed ec
  change G.IsInternalGroupoid
  rw [InternalReflGraph.isInternalGroupoid_iff]
  have hrG : IsInternalEqRel G.d G.c := hr
  obtain ⟨m, hm_d, hm_c⟩ :=
    hrG.trans (pullback.fst G.c G.d) (pullback.snd G.c G.d) pullback.condition
  obtain ⟨inv, hinv_d, hinv_c⟩ := hrG.symm
  refine ⟨m, inv, hm_d, hm_c, hinv_d, hinv_c,
    hrG.hom_ext (by simp [hm_d]) (by simp [hm_c]),
    hrG.hom_ext (by simp [hm_d]) (by simp [hm_c]),
    hrG.hom_ext (by simp [hm_d]) (by simp [hm_c]),
    hrG.hom_ext (by simp [hm_d, hinv_d]) (by simp [hm_c]),
    hrG.hom_ext (by simp [hm_d]) (by simp [hm_c, hinv_c])⟩

namespace InternalReflGraph

section BournProtomodular
variable [HasPullbacks C]

/-- In a Bourn-protomodular category, a monomorphism `m : M ⟶ Q.obj` into a point `Q` over `B`
is an isomorphism if both the splitting `Q.s` and the pullback projection `pullback.fst Q.p f`
factor through `m`. -/
lemma bourn_isIso_of_mono_of_fac (hB : IsBournProtomodular C)
    {E B M : C} (f : E ⟶ B) (Q : PtCat B) (m : M ⟶ Q.obj) [Mono m] (s' : B ⟶ M) (hs : s' ≫ m = Q.s)
    (k' : pullback Q.p f ⟶ M) (hk : k' ≫ m = pullback.fst Q.p f) : IsIso m := by
  let P : PtCat B := ⟨M, m ≫ Q.p, s', by rw [← assoc, hs, Q.sec]⟩
  let u : P ⟶ Q := ⟨m, rfl, hs⟩
  have : (PtCat.pullback f).ReflectsIsomorphisms := isBournProtomodular_iff.mp hB f
  let uPb : pullback P.p f ⟶ pullback Q.p f := ((PtCat.pullback f).map u).hom
  let invPb : pullback Q.p f ⟶ pullback P.p f :=
    pullback.lift k' (pullback.snd Q.p f) (by dsimp [P]; rw [← assoc, hk, pullback.condition])
  have h1 : uPb ≫ invPb = 𝟙 _ := pullback.hom_ext ((cancel_mono m).mp (by
    rw [assoc, assoc, ← assoc invPb, pullback.lift_fst, hk, id_comp]; dsimp [uPb, u]; simp))
    (by dsimp [uPb, invPb]; simp)
  have h2 : invPb ≫ uPb = 𝟙 _ :=
    pullback.hom_ext (by dsimp [uPb, invPb, u]; simp [hk]) (by dsimp [uPb, invPb]; simp)
  have : IsIso ((PtCat.pullback f).map u).hom := ⟨⟨invPb, h1, h2⟩⟩
  have : IsIso ((PtCat.pullback f).map u) := PtCat.isIso_of_isIso_hom _
  exact (PtCat.isIso_iff_isIso_hom u).mp (isIso_of_reflects_iso u (PtCat.pullback f))

/-- In a Bourn-protomodular category, a monomorphism into `pullback G.c G.d` through which both
unit sections `G.unitLeft` and `G.unitRight` factor is an isomorphism. -/
lemma bourn_isIso_of_mono_units (hB : IsBournProtomodular C)
    (G : InternalReflGraph C) {M : C} (m : M ⟶ pullback G.c G.d) [Mono m]
    (l₁ : G.G₁ ⟶ M) (hl₁ : l₁ ≫ m = G.unitLeft) (l₂ : G.G₁ ⟶ M) (hl₂ : l₂ ≫ m = G.unitRight) :
    IsIso m := by
  let Q : PtCat G.G₁ := ⟨pullback G.c G.d, pullback.fst G.c G.d, G.unitRight, G.unitRight_fst⟩
  have hfst : pullback.fst Q.p G.e =
      (pullback.fst Q.p G.e ≫ pullback.snd G.c G.d) ≫ G.unitLeft := by
    refine pullback.hom_ext ?_ (by rw [assoc, unitLeft_snd, comp_id])
    have hc : pullback.fst Q.p G.e ≫ pullback.fst G.c G.d = pullback.snd Q.p G.e ≫ G.e :=
      pullback.condition
    dsimp [Q] at hc ⊢
    rw [assoc, unitLeft_fst, assoc, ← pullback.condition_assoc, ← assoc, hc, assoc, G.ec_assoc]
  exact bourn_isIso_of_mono_of_fac hB G.e Q m l₂ hl₂
    (pullback.fst Q.p G.e ≫ pullback.snd G.c G.d ≫ l₁) (by rw [assoc, assoc, hl₁, ← assoc, ← hfst])

/-- In a Bourn-protomodular category with equalizers, two morphisms out of `pullback G.c G.d`
agree if they agree after precomposition with `G.unitLeft` and `G.unitRight`. -/
lemma bourn_units_hom_ext [HasEqualizers C] (hB : IsBournProtomodular C)
    (G : InternalReflGraph C) {Z : C} {g₁ g₂ : pullback G.c G.d ⟶ Z}
    (hL : G.unitLeft ≫ g₁ = G.unitLeft ≫ g₂) (hR : G.unitRight ≫ g₁ = G.unitRight ≫ g₂) :
    g₁ = g₂ := by
  have : IsIso (equalizer.ι g₁ g₂) := bourn_isIso_of_mono_units hB G (equalizer.ι g₁ g₂)
    (equalizer.lift G.unitLeft hL) (equalizer.lift_ι _ _)
    (equalizer.lift G.unitRight hR) (equalizer.lift_ι _ _)
  exact (cancel_epi (equalizer.ι g₁ g₂)).mp (equalizer.condition g₁ g₂)

/-- In a Bourn-protomodular category with finite limits, internal groupoid composition on a
reflexive graph `G` is uniquely determined by its left and right unit laws. -/
theorem IsInternalGroupoid.comp_unique [HasFiniteLimits C] (hB : IsBournProtomodular C)
    {G : InternalReflGraph C} {m₁ m₂ : pullback G.c G.d ⟶ G.G₁}
    (hL₁ : G.unitLeft ≫ m₁ = 𝟙 G.G₁) (hR₁ : G.unitRight ≫ m₁ = 𝟙 G.G₁)
    (hL₂ : G.unitLeft ≫ m₂ = 𝟙 G.G₁) (hR₂ : G.unitRight ≫ m₂ = 𝟙 G.G₁) : m₁ = m₂ :=
  bourn_units_hom_ext hB G (hL₁.trans hL₂.symm) (hR₁.trans hR₂.symm)

private lemma inv_eq_of_left_of_right_gen {G : InternalReflGraph C} {m : pullback G.c G.d ⟶ G.G₁}
    (hm_d : m ≫ G.d = pullback.fst G.c G.d ≫ G.d) (hm_c : m ≫ G.c = pullback.snd G.c G.d ≫ G.c)
    (hL : G.unitLeft ≫ m = 𝟙 G.G₁) (hR : G.unitRight ≫ m = 𝟙 G.G₁)
    (hassoc : G.assocLeft m hm_c ≫ m = G.assocRight m hm_d ≫ m) {W : C} {f i₁ i₂ : W ⟶ G.G₁}
    (hi₁_c : i₁ ≫ G.c = f ≫ G.d) (hleft : pullback.lift i₁ f hi₁_c ≫ m = f ≫ G.c ≫ G.e)
    (hi₂_d : i₂ ≫ G.d = f ≫ G.c) (hright : pullback.lift f i₂ hi₂_d.symm ≫ m = f ≫ G.d ≫ G.e) :
    i₁ = i₂ := by
  let t : W ⟶ pullback (pullback.snd G.c G.d ≫ G.c) G.d :=
    pullback.lift (pullback.lift i₁ f hi₁_c) i₂ (by rw [pullback.lift_snd_assoc, hi₂_d])
  have h1 : t ≫ G.assocLeft m hm_c = i₂ ≫ G.unitLeft := pullback.hom_ext
    (by dsimp [t, assocLeft]; rw [assoc, pullback.lift_fst, pullback.lift_fst_assoc, hleft,
          assoc, unitLeft_fst, ← assoc, ← assoc, hi₂_d]) (by dsimp [t, assocLeft]; simp)
  have hmid : t ≫ pullback.lift
      (pullback.fst (pullback.snd G.c G.d ≫ G.c) G.d ≫ pullback.snd G.c G.d)
      (pullback.snd (pullback.snd G.c G.d ≫ G.c) G.d)
      (by simpa only [assoc] using
        pullback.condition (f := pullback.snd G.c G.d ≫ G.c) (g := G.d)) =
      pullback.lift f i₂ hi₂_d.symm := pullback.hom_ext (by dsimp [t]; simp) (by dsimp [t]; simp)
  have h2 : t ≫ G.assocRight m hm_d = i₁ ≫ G.unitRight := pullback.hom_ext
    (by dsimp [t, assocRight]; simp)
    (by dsimp [assocRight]; rw [assoc, pullback.lift_snd, ← assoc, hmid, hright,
          assoc, unitRight_snd, ← assoc, ← assoc, hi₁_c])
  calc i₁ = (t ≫ G.assocRight m hm_d) ≫ m := by rw [h2, assoc, hR, comp_id]
    _ = (t ≫ G.assocLeft m hm_c) ≫ m := by rw [assoc, ← hassoc, assoc]
    _ = i₂ := by rw [h1, assoc, hL, comp_id]

/-- In a Bourn-protomodular category with finite limits, internal groupoid inversion on a reflexive
graph `G` is unique whenever an internal groupoid structure exists. -/
theorem IsInternalGroupoid.inv_unique [HasFiniteLimits C] (hB : IsBournProtomodular C)
    {G : InternalReflGraph C} {m₁ m₂ : pullback G.c G.d ⟶ G.G₁} {inv₁ inv₂ : G.G₁ ⟶ G.G₁}
    (hm₁_d : m₁ ≫ G.d = pullback.fst G.c G.d ≫ G.d)
    (hm₁_c : m₁ ≫ G.c = pullback.snd G.c G.d ≫ G.c) (hinv₁_c : inv₁ ≫ G.c = G.d)
    (hL₁ : G.unitLeft ≫ m₁ = 𝟙 G.G₁) (hR₁ : G.unitRight ≫ m₁ = 𝟙 G.G₁)
    (hassoc₁ : G.assocLeft m₁ hm₁_c ≫ m₁ = G.assocRight m₁ hm₁_d ≫ m₁)
    (hinv₁_left : pullback.lift inv₁ (𝟙 G.G₁) (by rw [hinv₁_c, id_comp]) ≫ m₁ = G.c ≫ G.e)
    (hinv₂_d : inv₂ ≫ G.d = G.c) (hL₂ : G.unitLeft ≫ m₂ = 𝟙 G.G₁) (hR₂ : G.unitRight ≫ m₂ = 𝟙 G.G₁)
    (hinv₂_right : pullback.lift (𝟙 G.G₁) inv₂ (by rw [id_comp, hinv₂_d]) ≫ m₂ = G.d ≫ G.e) :
    inv₁ = inv₂ := by
  obtain rfl : m₁ = m₂ := comp_unique hB hL₁ hR₁ hL₂ hR₂
  exact inv_eq_of_left_of_right_gen hm₁_d hm₁_c hL₁ hR₁ hassoc₁
    (by rw [hinv₁_c, id_comp]) (by simpa [id_comp] using hinv₁_left)
    (by rw [hinv₂_d, id_comp]) (by simpa [id_comp] using hinv₂_right)

end BournProtomodular

section RegularQuotientClosure
variable [Regular C]

private lemma isRegularEpi_map₂ (hB : IsBournProtomodular C)
    {G H : InternalReflGraph C} (φ : G ⟶ H) [IsRegularEpi φ.φ₁] : IsRegularEpi (map₂ φ) := by
  let fac := Regular.strongEpiMonoFactorisation (map₂ φ)
  have hl₁ : CommSq (G.unitLeft ≫ fac.e) φ.φ₁ fac.m H.unitLeft :=
    ⟨by rw [assoc, fac.fac, unitLeft_map₂]⟩
  have hl₂ : CommSq (G.unitRight ≫ fac.e) φ.φ₁ fac.m H.unitRight :=
    ⟨by rw [assoc, fac.fac, unitRight_map₂]⟩
  have : IsIso fac.m := bourn_isIso_of_mono_units hB H fac.m
    hl₁.lift hl₁.fac_right hl₂.lift hl₂.fac_right
  have : StrongEpi (map₂ φ) := by rw [← fac.fac]; exact strongEpi_comp fac.e fac.m
  exact isRegularEpi_of_strongEpi (map₂ φ)

private lemma epi_map₃ (hB : IsBournProtomodular C)
    {G H : InternalReflGraph C} (φ : G ⟶ H) [IsRegularEpi φ.φ₁] : Epi (map₃ φ) := by
  have : IsRegularEpi (map₂ φ) := isRegularEpi_map₂ hB φ
  let fac := Regular.strongEpiMonoFactorisation (map₃ φ)
  let uL : pullback H.c H.d ⟶ pullback (pullback.snd H.c H.d ≫ H.c) H.d :=
    pullback.lift (𝟙 _) (pullback.snd H.c H.d ≫ H.c ≫ H.e) (by simp)
  let uL_G : pullback G.c G.d ⟶ pullback (pullback.snd G.c G.d ≫ G.c) G.d :=
    pullback.lift (𝟙 _) (pullback.snd G.c G.d ≫ G.c ≫ G.e) (by simp)
  let uR : H.G₁ ⟶ pullback (pullback.snd H.c H.d ≫ H.c) H.d :=
    pullback.lift (H.d ≫ H.e ≫ H.unitLeft) (𝟙 H.G₁) (by simp)
  let uR_G : G.G₁ ⟶ pullback (pullback.snd G.c G.d ≫ G.c) G.d :=
    pullback.lift (G.d ≫ G.e ≫ G.unitLeft) (𝟙 G.G₁) (by simp)
  have huL : CommSq (uL_G ≫ fac.e) (map₂ φ) fac.m uL := ⟨by
    rw [assoc, fac.fac]; exact pullback.hom_ext (by dsimp [uL, uL_G]; simp)
      (by dsimp [uL, uL_G]; simp)⟩
  have huR : CommSq (uR_G ≫ fac.e) φ.φ₁ fac.m uR := ⟨by
    rw [assoc, fac.fac]; exact pullback.hom_ext (by dsimp [uR, uR_G]; simp)
      (by dsimp [uR, uR_G]; simp)⟩
  let QL : PtCat (pullback H.c H.d) :=
    ⟨pullback (pullback.snd H.c H.d ≫ H.c) H.d, pullback.fst _ _, uL, pullback.lift_fst _ _ _⟩
  let eH₂ : H.G₀ ⟶ pullback H.c H.d := H.e ≫ H.unitLeft
  have hfstL : pullback.fst QL.p eH₂ =
      (pullback.fst QL.p eH₂ ≫ pullback.snd (pullback.snd H.c H.d ≫ H.c) H.d) ≫ uR := by
    refine pullback.hom_ext ?_ (by dsimp [uR]; rw [assoc, pullback.lift_snd, comp_id])
    have hc : pullback.fst QL.p eH₂ ≫ pullback.fst (pullback.snd H.c H.d ≫ H.c) H.d =
        pullback.snd QL.p eH₂ ≫ eH₂ := pullback.condition
    dsimp [QL, uR] at hc ⊢
    rw [assoc, pullback.lift_fst, assoc,
      ← pullback.condition_assoc (f := pullback.snd H.c H.d ≫ H.c) (g := H.d), ← assoc, hc, assoc]
    dsimp [eH₂]; simp
  have : IsIso fac.m := bourn_isIso_of_mono_of_fac hB eH₂ QL fac.m huL.lift huL.fac_right
    (pullback.fst QL.p eH₂ ≫ pullback.snd (pullback.snd H.c H.d ≫ H.c) H.d ≫ huR.lift)
    (by rw [assoc, assoc, huR.fac_right, ← assoc, ← hfstL])
  have : StrongEpi (map₃ φ) := by rw [← fac.fac]; exact strongEpi_comp fac.e fac.m
  exact (IsRegularEpi.getStruct (map₃ φ) (h := isRegularEpi_of_strongEpi (map₃ φ))).epi

private lemma coeq_comp_of_regularEpi_hom (hB : IsBournProtomodular C)
    {G H : InternalReflGraph C} (φ : G ⟶ H) {mG : pullback G.c G.d ⟶ G.G₁}
    (hLG : G.unitLeft ≫ mG = 𝟙 G.G₁) (hRG : G.unitRight ≫ mG = 𝟙 G.G₁) :
    pullback.fst (map₂ φ) (map₂ φ) ≫ (mG ≫ φ.φ₁) =
      pullback.snd (map₂ φ) (map₂ φ) ≫ (mG ≫ φ.φ₁) := by
  let EqG : InternalReflGraph C :=
    { G₁ := pullback φ.φ₁ φ.φ₁, G₀ := pullback φ.φ₀ φ.φ₀
      d := pullback.lift (pullback.fst φ.φ₁ φ.φ₁ ≫ G.d) (pullback.snd φ.φ₁ φ.φ₁ ≫ G.d)
        (by rw [assoc, ← φ.comm_d, ← assoc, pullback.condition, assoc, φ.comm_d, assoc])
      c := pullback.lift (pullback.fst φ.φ₁ φ.φ₁ ≫ G.c) (pullback.snd φ.φ₁ φ.φ₁ ≫ G.c)
        (by rw [assoc, ← φ.comm_c, ← assoc, pullback.condition, assoc, φ.comm_c, assoc])
      e := pullback.lift (pullback.fst φ.φ₀ φ.φ₀ ≫ G.e) (pullback.snd φ.φ₀ φ.φ₀ ≫ G.e)
        (by rw [assoc, φ.comm_e, ← assoc, pullback.condition, assoc, ← φ.comm_e, assoc])
      ed := pullback.hom_ext (by simp) (by simp), ec := pullback.hom_ext (by simp) (by simp) }
  let q_iso : pullback (map₂ φ) (map₂ φ) ⟶ pullback EqG.c EqG.d := pullback.lift
    (pullback.lift (pullback.fst (map₂ φ) (map₂ φ) ≫ pullback.fst G.c G.d)
      (pullback.snd (map₂ φ) (map₂ φ) ≫ pullback.fst G.c G.d)
      (by rw [assoc, ← map₂_fst, ← assoc, pullback.condition, assoc, map₂_fst, assoc]))
    (pullback.lift (pullback.fst (map₂ φ) (map₂ φ) ≫ pullback.snd G.c G.d)
      (pullback.snd (map₂ φ) (map₂ φ) ≫ pullback.snd G.c G.d)
      (by rw [assoc, ← map₂_snd, ← assoc, pullback.condition, assoc, map₂_snd, assoc]))
    (pullback.hom_ext (by dsimp [EqG]; simp [pullback.condition])
      (by dsimp [EqG]; simp [pullback.condition]))
  let q_inv : pullback EqG.c EqG.d ⟶ pullback (map₂ φ) (map₂ φ) := pullback.lift
    (pullback.lift (pullback.fst EqG.c EqG.d ≫ pullback.fst φ.φ₁ φ.φ₁)
      (pullback.snd EqG.c EqG.d ≫ pullback.fst φ.φ₁ φ.φ₁)
      (by simpa [EqG] using pullback.condition (f := EqG.c) (g := EqG.d) =≫ pullback.fst φ.φ₀ φ.φ₀))
    (pullback.lift (pullback.fst EqG.c EqG.d ≫ pullback.snd φ.φ₁ φ.φ₁)
      (pullback.snd EqG.c EqG.d ≫ pullback.snd φ.φ₁ φ.φ₁)
      (by simpa [EqG] using pullback.condition (f := EqG.c) (g := EqG.d) =≫ pullback.snd φ.φ₀ φ.φ₀))
    (pullback.hom_ext (by simp [pullback.condition]) (by simp [pullback.condition]))
  have hq_ret : q_iso ≫ q_inv = 𝟙 _ := pullback.hom_ext
    (pullback.hom_ext (by dsimp [q_iso, q_inv]; simp) (by dsimp [q_iso, q_inv]; simp))
    (pullback.hom_ext (by dsimp [q_iso, q_inv]; simp) (by dsimp [q_iso, q_inv]; simp))
  have heq : (q_inv ≫ pullback.fst (map₂ φ) (map₂ φ)) ≫ mG ≫ φ.φ₁ =
      (q_inv ≫ pullback.snd (map₂ φ) (map₂ φ)) ≫ mG ≫ φ.φ₁ := by
    refine bourn_units_hom_ext hB EqG ?_ ?_
    · have h₁ : EqG.unitLeft ≫ q_inv ≫ pullback.fst (map₂ φ) (map₂ φ) =
          pullback.fst φ.φ₁ φ.φ₁ ≫ G.unitLeft := pullback.hom_ext
        (by dsimp [EqG, q_inv, unitLeft]; simp) (by dsimp [EqG, q_inv, unitLeft]; simp)
      have h₂ : EqG.unitLeft ≫ q_inv ≫ pullback.snd (map₂ φ) (map₂ φ) =
          pullback.snd φ.φ₁ φ.φ₁ ≫ G.unitLeft := pullback.hom_ext
        (by dsimp [EqG, q_inv, unitLeft]; simp) (by dsimp [EqG, q_inv, unitLeft]; simp)
      rw [← assoc EqG.unitLeft, h₁, assoc, ← assoc G.unitLeft, hLG, id_comp,
        ← assoc EqG.unitLeft, h₂, assoc, ← assoc G.unitLeft, hLG, id_comp, pullback.condition]
    · have h₁ : EqG.unitRight ≫ q_inv ≫ pullback.fst (map₂ φ) (map₂ φ) =
          pullback.fst φ.φ₁ φ.φ₁ ≫ G.unitRight := pullback.hom_ext
        (by dsimp [EqG, q_inv, unitRight]; simp) (by dsimp [EqG, q_inv, unitRight]; simp)
      have h₂ : EqG.unitRight ≫ q_inv ≫ pullback.snd (map₂ φ) (map₂ φ) =
          pullback.snd φ.φ₁ φ.φ₁ ≫ G.unitRight := pullback.hom_ext
        (by dsimp [EqG, q_inv, unitRight]; simp) (by dsimp [EqG, q_inv, unitRight]; simp)
      rw [← assoc EqG.unitRight, h₁, assoc, ← assoc G.unitRight, hRG, id_comp,
        ← assoc EqG.unitRight, h₂, assoc, ← assoc G.unitRight, hRG, id_comp, pullback.condition]
  calc pullback.fst (map₂ φ) (map₂ φ) ≫ mG ≫ φ.φ₁
    _ = q_iso ≫ (q_inv ≫ pullback.fst (map₂ φ) (map₂ φ)) ≫ mG ≫ φ.φ₁ := by
      simp only [← assoc, hq_ret, id_comp]
    _ = q_iso ≫ (q_inv ≫ pullback.snd (map₂ φ) (map₂ φ)) ≫ mG ≫ φ.φ₁ := by rw [heq]
    _ = pullback.snd (map₂ φ) (map₂ φ) ≫ mG ≫ φ.φ₁ := by simp only [← assoc, hq_ret, id_comp]

private lemma assoc_of_regularEpi_hom {G H : InternalReflGraph C} (φ : G ⟶ H) [Epi (map₃ φ)]
    {mG : pullback G.c G.d ⟶ G.G₁} {mH : pullback H.c H.d ⟶ H.G₁}
    (hmH_fac : map₂ φ ≫ mH = mG ≫ φ.φ₁)
    (hmG_d : mG ≫ G.d = pullback.fst G.c G.d ≫ G.d) (hmG_c : mG ≫ G.c = pullback.snd G.c G.d ≫ G.c)
    (hmH_d : mH ≫ H.d = pullback.fst H.c H.d ≫ H.d) (hmH_c : mH ≫ H.c = pullback.snd H.c H.d ≫ H.c)
    (hassocG : G.assocLeft mG hmG_c ≫ mG = G.assocRight mG hmG_d ≫ mG) :
    H.assocLeft mH hmH_c ≫ mH = H.assocRight mH hmH_d ≫ mH := by
  refine (cancel_epi (map₃ φ)).mp ?_
  have hL_fac : map₃ φ ≫ H.assocLeft mH hmH_c = G.assocLeft mG hmG_c ≫ map₂ φ := pullback.hom_ext
    (by dsimp [assocLeft]; rw [assoc, pullback.lift_fst, map₃_fst_assoc, hmH_fac,
          assoc, map₂_fst, pullback.lift_fst_assoc, assoc]) (by dsimp [assocLeft]; simp)
  have hR_inner : map₃ φ ≫ pullback.lift
      (pullback.fst (pullback.snd H.c H.d ≫ H.c) H.d ≫ pullback.snd H.c H.d)
      (pullback.snd (pullback.snd H.c H.d ≫ H.c) H.d)
      (by simpa only [assoc] using
        pullback.condition (f := pullback.snd H.c H.d ≫ H.c) (g := H.d)) =
      pullback.lift (pullback.fst (pullback.snd G.c G.d ≫ G.c) G.d ≫ pullback.snd G.c G.d)
        (pullback.snd (pullback.snd G.c G.d ≫ G.c) G.d)
        (by simpa only [assoc] using
          pullback.condition (f := pullback.snd G.c G.d ≫ G.c) (g := G.d)) ≫ map₂ φ :=
    pullback.hom_ext (by simp) (by simp)
  have hR_fac : map₃ φ ≫ H.assocRight mH hmH_d = G.assocRight mG hmG_d ≫ map₂ φ := pullback.hom_ext
    (by dsimp [assocRight]; simp)
    (by dsimp [assocRight]; rw [assoc, pullback.lift_snd, ← assoc, hR_inner, assoc, hmH_fac,
          ← assoc]; simp)
  rw [← assoc, hL_fac, assoc, hmH_fac, ← assoc, hassocG, assoc, ← hmH_fac, ← assoc, ← hR_fac, assoc]

/-- **Gran's Regular Quotient Closure Theorem**: in a regular Bourn-protomodular category,
internal groupoids are closed in `InternalReflGraph C` under levelwise regular epimorphisms
(`[IsRegularEpi φ.φ₀] [IsRegularEpi φ.φ₁]`). -/
theorem IsInternalGroupoid.of_regularEpi_hom (hB : IsBournProtomodular C)
    {G H : InternalReflGraph C} (φ : G ⟶ H) [IsRegularEpi φ.φ₀] [IsRegularEpi φ.φ₁]
    (hG : G.IsInternalGroupoid) : H.IsInternalGroupoid := by
  obtain ⟨mG, invG, hmG_d, hmG_c, hinvG_d, hinvG_c, hLG, hRG, hassocG, hleftG, hrightG⟩ := hG
  have : IsRegularEpi (map₂ φ) := isRegularEpi_map₂ hB φ
  have : Epi φ.φ₀ := (IsRegularEpi.getStruct φ.φ₀).epi
  have : Epi φ.φ₁ := (IsRegularEpi.getStruct φ.φ₁).epi
  have : Epi (map₂ φ) := (IsRegularEpi.getStruct (map₂ φ)).epi
  have : Epi (map₃ φ) := epi_map₃ hB φ
  let hc₁ := (effectiveEpiStructOfRegularEpi
    (IsRegularEpi.getStruct φ.φ₁)).isColimitCoforkOfIsPullback (IsKernelPair.of_hasPullback φ.φ₁)
  let hc₂ := (effectiveEpiStructOfRegularEpi
    (IsRegularEpi.getStruct (map₂ φ))).isColimitCoforkOfIsPullback
    (IsKernelPair.of_hasPullback (map₂ φ))
  let mH : pullback H.c H.d ⟶ H.G₁ :=
    hc₂.desc (Cofork.ofπ (mG ≫ φ.φ₁) (coeq_comp_of_regularEpi_hom hB φ hLG hRG))
  have hmH_fac : map₂ φ ≫ mH = mG ≫ φ.φ₁ := Cofork.IsColimit.π_desc hc₂
  have hmH_d : mH ≫ H.d = pullback.fst H.c H.d ≫ H.d := (cancel_epi (map₂ φ)).mp (by
    rw [← assoc, hmH_fac, assoc, φ.comm_d, ← assoc, hmG_d, assoc, ← φ.comm_d, ← map₂_fst_assoc])
  have hmH_c : mH ≫ H.c = pullback.snd H.c H.d ≫ H.c := (cancel_epi (map₂ φ)).mp (by
    rw [← assoc, hmH_fac, assoc, φ.comm_c, ← assoc, hmG_c, assoc, ← φ.comm_c, ← map₂_snd_assoc])
  have hLH : H.unitLeft ≫ mH = 𝟙 H.G₁ := (cancel_epi φ.φ₁).mp (by
    rw [← assoc, ← unitLeft_map₂, assoc, hmH_fac, ← assoc, hLG, id_comp, comp_id])
  have hRH : H.unitRight ≫ mH = 𝟙 H.G₁ := (cancel_epi φ.φ₁).mp (by
    rw [← assoc, ← unitRight_map₂, assoc, hmH_fac, ← assoc, hRG, id_comp, comp_id])
  have hassocH := assoc_of_regularEpi_hom φ hmH_fac hmG_d hmG_c hmH_d hmH_c hassocG
  have hcoeq_inv : pullback.fst φ.φ₁ φ.φ₁ ≫ (invG ≫ φ.φ₁) =
      pullback.snd φ.φ₁ φ.φ₁ ≫ (invG ≫ φ.φ₁) := by
    let p₁ := pullback.fst φ.φ₁ φ.φ₁; let p₂ := pullback.snd φ.φ₁ φ.φ₁
    have hp_eq : p₁ ≫ φ.φ₁ = p₂ ≫ φ.φ₁ := pullback.condition
    have hi₁_c : (p₁ ≫ invG ≫ φ.φ₁) ≫ H.c = (p₁ ≫ φ.φ₁) ≫ H.d := by
      rw [assoc, assoc, φ.comm_c, ← assoc invG, hinvG_c, assoc, ← φ.comm_d]
    have hi₂_d : (p₂ ≫ invG ≫ φ.φ₁) ≫ H.d = (p₁ ≫ φ.φ₁) ≫ H.c := by
      rw [hp_eq, assoc, assoc, φ.comm_d, ← assoc invG, hinvG_d, assoc, ← φ.comm_c]
    refine inv_eq_of_left_of_right_gen hmH_d hmH_c hLH hRH hassocH (f := p₁ ≫ φ.φ₁)
      hi₁_c ?_ hi₂_d ?_
    · have hl : pullback.lift (p₁ ≫ invG ≫ φ.φ₁) (p₁ ≫ φ.φ₁) hi₁_c =
          p₁ ≫ pullback.lift invG (𝟙 G.G₁) (by rw [hinvG_c, id_comp]) ≫ map₂ φ :=
        pullback.hom_ext (by simp) (by simp)
      rw [hl, assoc, assoc, hmH_fac, ← assoc (pullback.lift _ _ _), hleftG,
        assoc, φ.comm_e, ← φ.comm_c_assoc, assoc]
    · have hr : pullback.lift (p₁ ≫ φ.φ₁) (p₂ ≫ invG ≫ φ.φ₁) hi₂_d.symm =
          p₂ ≫ pullback.lift (𝟙 G.G₁) invG (by rw [id_comp, hinvG_d]) ≫ map₂ φ :=
        pullback.hom_ext (by simp [hp_eq]) (by simp)
      rw [hr, assoc, assoc, hmH_fac, ← assoc (pullback.lift _ _ _), hrightG,
        assoc, φ.comm_e, ← φ.comm_d_assoc, ← assoc, ← hp_eq, assoc]
  let invH : H.G₁ ⟶ H.G₁ := hc₁.desc (Cofork.ofπ (invG ≫ φ.φ₁) hcoeq_inv)
  have hinvH_fac : φ.φ₁ ≫ invH = invG ≫ φ.φ₁ := Cofork.IsColimit.π_desc hc₁
  have hinvH_d : invH ≫ H.d = H.c := (cancel_epi φ.φ₁).mp (by
    rw [← assoc, hinvH_fac, assoc, φ.comm_d, ← assoc, hinvG_d, φ.comm_c])
  have hinvH_c : invH ≫ H.c = H.d := (cancel_epi φ.φ₁).mp (by
    rw [← assoc, hinvH_fac, assoc, φ.comm_c, ← assoc, hinvG_c, φ.comm_d])
  have hleftH : pullback.lift invH (𝟙 H.G₁) (by rw [hinvH_c, id_comp]) ≫ mH = H.c ≫ H.e :=
    (cancel_epi φ.φ₁).mp (by
      have hl : φ.φ₁ ≫ pullback.lift invH (𝟙 H.G₁) (by rw [hinvH_c, id_comp]) =
          pullback.lift invG (𝟙 G.G₁) (by rw [hinvG_c, id_comp]) ≫ map₂ φ :=
        pullback.hom_ext (by simp [hinvH_fac]) (by simp)
      rw [← assoc, hl, assoc, hmH_fac, ← assoc, hleftG, assoc, φ.comm_e, ← assoc, ← φ.comm_c,
        assoc])
  have hrightH : pullback.lift (𝟙 H.G₁) invH (by rw [id_comp, hinvH_d]) ≫ mH = H.d ≫ H.e :=
    (cancel_epi φ.φ₁).mp (by
      have hr : φ.φ₁ ≫ pullback.lift (𝟙 H.G₁) invH (by rw [id_comp, hinvH_d]) =
          pullback.lift (𝟙 G.G₁) invG (by rw [id_comp, hinvG_d]) ≫ map₂ φ :=
        pullback.hom_ext (by simp) (by simp [hinvH_fac])
      rw [← assoc, hr, assoc, hmH_fac, ← assoc, hrightG, assoc, φ.comm_e, ← assoc, ← φ.comm_d,
        assoc])
  exact ⟨mH, invH, hmH_d, hmH_c, hinvH_d, hinvH_c, hLH, hRH, hassocH, hleftH, hrightH⟩

end RegularQuotientClosure
end InternalReflGraph

section InternalGroupoidWitnesses

/-- A non-diagonal internal equivalence relation on $S_3 \times S_3$ in `GrpCat.{0}` forms a
nontrivial internal groupoid. -/
lemma exists_nontrivial_isInternalGroupoid :
    ∃ (G : InternalReflGraph GrpCat.{0}),
      Nontrivial G.G₁ ∧ Nontrivial G.G₀ ∧ G.d ≠ G.c ∧ G.IsInternalGroupoid := by
  obtain ⟨G₁, G₀, hG₁, hG₀, d, c, hne, hr⟩ := exists_nontrivial_isInternalEqRel
  obtain ⟨e, ed, ec⟩ := hr.refl
  exact ⟨InternalReflGraph.ofReflexivePair d c e ed ec, hG₁, hG₀, hne,
    hr.isInternalGroupoid e ed ec⟩

/-- By the Eckmann--Hilton argument, on $S_3 = \mathrm{Perm}(\mathrm{Fin}\ 3)$, the reflexive
graph $S_3 \rightrightarrows 1$ in `GrpCat.{0}` is not an internal groupoid. -/
lemma exists_nontrivial_not_isInternalGroupoid :
    ∃ (G : InternalReflGraph GrpCat.{0}), Nontrivial G.G₁ ∧ ¬ G.IsInternalGroupoid := by
  let S3 := Equiv.Perm (Fin 3)
  have hnc : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 : S3) ≠
      Equiv.swap 1 2 * Equiv.swap 0 1 := by decide
  have : Nontrivial S3 := ⟨Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1, hnc⟩
  let G : InternalReflGraph GrpCat.{0} := ⟨GrpCat.of S3, GrpCat.of PUnit, 0, 0, 0, rfl, rfl⟩
  refine ⟨G, inferInstance, fun ⟨m, _, _, _, _, _, hL, hR, _, _, _⟩ ↦ hnc ?_⟩
  let σ : S3 := Equiv.swap 0 1; let τ : S3 := Equiv.swap 1 2
  let a : (pullback G.c G.d : GrpCat.{0}) := G.unitRight σ
  let b : (pullback G.c G.d : GrpCat.{0}) := G.unitLeft τ
  have ha₁ : pullback.fst G.c G.d a = σ := ConcreteCategory.congr_hom G.unitRight_fst σ
  have ha₂ : pullback.snd G.c G.d a = 1 := ConcreteCategory.congr_hom G.unitRight_snd σ
  have hb₁ : pullback.fst G.c G.d b = 1 := ConcreteCategory.congr_hom G.unitLeft_fst τ
  have hb₂ : pullback.snd G.c G.d b = τ := ConcreteCategory.congr_hom G.unitLeft_snd τ
  have hab : a * b = b * a := GrpCat.elHom_inj (pullback.hom_ext
    (by rw [GrpCat.elHom_comp, GrpCat.elHom_comp, map_mul, map_mul, ha₁, hb₁, mul_one, one_mul])
    (by rw [GrpCat.elHom_comp, GrpCat.elHom_comp, map_mul, map_mul, ha₂, hb₂, mul_one, one_mul]))
  have hma : m a = σ := ConcreteCategory.congr_hom hR σ
  have hmb : m b = τ := ConcreteCategory.congr_hom hL τ
  simpa only [map_mul, hma, hmb] using congr_arg m hab

end InternalGroupoidWitnesses
end CategoryTheory
