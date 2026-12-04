module

public import PaperLib.CategoryTheory.Limits.RelTwistedArrow.Basic
public import PaperLib.CategoryTheory.Limits.ZeroCofinal.Basic

/-!
# Pushout/Pullback Adjunctions, Factorization Subcategories, and Fiber Equivalence

This module develops functoriality of `CategoryTheory.RelTwistedArrow` along maps $f : I \to I'$
via `pushoutFunctor` and `comapFunctor`, coreflective target and source-factorization subcategories
(`TargetSubcat`, `FactorSubcat`, `SourceFactorSubcat`) with their adjunctions, cofinality, and
zero-cofinality, and the fiberwise product equivalence
$\mathrm{Tw}(I)_\phi \simeq \prod_{i' \in I'} \mathrm{Tw}(I_{i'})$
(`CategoryTheory.RelTwistedArrow.fiberEquivalence`).

## Main declarations

- `CategoryTheory.RelTwistedArrow.pushoutFunctor`, `CategoryTheory.RelTwistedArrow.comapFunctor`,
  `CategoryTheory.RelTwistedArrow.full_comapFunctor`,
  `CategoryTheory.RelTwistedArrow.isZeroCofinal_comapFunctor`: functorial pushout and pullback
  along $f : I \to I'$, fullness for surjections, and zero-cofinality.
- `CategoryTheory.RelTwistedArrow.targetProp`, `CategoryTheory.RelTwistedArrow.TargetSubcat`,
  `CategoryTheory.RelTwistedArrow.targetAdjunction`,
  `CategoryTheory.RelTwistedArrow.pushoutTargetAdjunction`,
  `CategoryTheory.RelTwistedArrow.final_comapToTarget`: coreflective target subcategory
  $\mathrm{Tw}(I)^f$ and cofinality of `comapToTarget f`.
- `CategoryTheory.RelTwistedArrow.factorProp`, `CategoryTheory.RelTwistedArrow.FactorSubcat`,
  `CategoryTheory.RelTwistedArrow.sourceFactorProp`,
  `CategoryTheory.RelTwistedArrow.SourceFactorSubcat`,
  `CategoryTheory.RelTwistedArrow.sourceFactorAdjunction`,
  `CategoryTheory.RelTwistedArrow.factorSourceFactorAdjunction`,
  `CategoryTheory.RelTwistedArrow.final_factorToSourceFactor`,
  `CategoryTheory.RelTwistedArrow.isZeroCofinal_factorIncl`: factorization subcategories
  $\mathrm{Tw}(I)_\phi$ and ${}^\phi\mathrm{Tw}(I)$, their adjunctions, cofinality, and
  zero-cofinality.
- `CategoryTheory.RelTwistedArrow.MapFiber`, `CategoryTheory.RelTwistedArrow.fiberProjFunctor`,
  `CategoryTheory.RelTwistedArrow.glueFiberQuotient`,
  `CategoryTheory.RelTwistedArrow.fiberGlueFunctor`,
  `CategoryTheory.RelTwistedArrow.fiberEquivalence`: fiberwise projection, gluing, and categorical
  product equivalence over fibers of $\phi$.
-/

@[expose] public section

namespace CategoryTheory

section RelTwistedArrowFiber

universe u u'

namespace RelTwistedArrow

/-- Componentwise pushout functor $\xi : \mathrm{Tw}(I) \to \mathrm{Tw}(I')$ along $f : I \to I'$.
-/
@[simps]
def pushoutFunctor {I : Type u} {I' : Type u'} (f : I → I') :
    RelTwistedArrow I ⥤ RelTwistedArrow I' where
  obj a := ⟨SurjectionQuotient.pushoutMap f a.src, SurjectionQuotient.pushoutMap f a.tgt,
    SurjectionQuotient.pushoutMap_mono f a.tgt_le_src⟩
  map h := homOfLE ⟨SurjectionQuotient.pushoutMap_mono f (leOfHom h).1,
    SurjectionQuotient.pushoutMap_mono f (leOfHom h).2⟩

/-- Pushing out along `id` yields the identity functor on `RelTwistedArrow I`. -/
@[simp, grind =]
lemma pushoutFunctor_id (I : Type u) :
    pushoutFunctor (id : I → I) = 𝟭 (RelTwistedArrow I) := by
  refine Functor.ext (fun _ ↦ by apply RelTwistedArrow.ext <;> simp)
    (fun _ _ _ ↦ Subsingleton.elim _ _)

/-- Pushing out along a composite `g ∘ f` equals the composite
`pushoutFunctor f ⋙ pushoutFunctor g`. -/
@[simp, grind =]
lemma pushoutFunctor_comp {I : Type u} {I' : Type u'} {I'' : Type*}
    (f : I → I') (g : I' → I'') :
    pushoutFunctor (g ∘ f) = pushoutFunctor f ⋙ pushoutFunctor g := by
  refine Functor.ext (fun _ ↦ by apply RelTwistedArrow.ext <;> simp)
    (fun _ _ _ ↦ Subsingleton.elim _ _)

/-- Componentwise pullback functor $\mathrm{Tw}(I') \to \mathrm{Tw}(I)$ along $f : I \to I'$. -/
@[simps]
def comapFunctor {I : Type u} {I' : Type u'} (f : I → I') :
    RelTwistedArrow I' ⥤ RelTwistedArrow I where
  obj a' := ⟨SurjectionQuotient.comap f a'.src, SurjectionQuotient.comap f a'.tgt,
    SurjectionQuotient.comap_mono f a'.tgt_le_src⟩
  map h := homOfLE ⟨SurjectionQuotient.comap_mono f (leOfHom h).1,
    SurjectionQuotient.comap_mono f (leOfHom h).2⟩

/-- Pulling back along `id` yields the identity functor on `RelTwistedArrow I`. -/
@[simp, grind =]
lemma comapFunctor_id (I : Type u) :
    comapFunctor (id : I → I) = 𝟭 (RelTwistedArrow I) := by
  refine Functor.ext (fun _ ↦ by apply RelTwistedArrow.ext <;> simp)
    (fun _ _ _ ↦ Subsingleton.elim _ _)

/-- Pulling back along a composite `g ∘ f` equals the contravariant composite
`comapFunctor g ⋙ comapFunctor f`. -/
@[simp, grind =]
lemma comapFunctor_comp {I : Type u} {I' : Type u'} {I'' : Type*}
    (f : I → I') (g : I' → I'') :
    comapFunctor (g ∘ f) = comapFunctor g ⋙ comapFunctor f := by
  refine Functor.ext (fun _ ↦ by apply RelTwistedArrow.ext <;> simp)
    (fun _ _ _ ↦ Subsingleton.elim _ _)

/-- For any map $f : I \to I'$, `RelTwistedArrow.comapFunctor` is faithful. -/
instance faithful_comapFunctor {I : Type u} {I' : Type u'} (f : I → I') :
    (comapFunctor f).Faithful where
  map_injective _ := Subsingleton.elim _ _

/-- When $f : I \twoheadrightarrow I'$ is surjective, `comapFunctor f` is full. -/
theorem full_comapFunctor {I : Type u} {I' : Type u'} {f : I → I'}
    (hf : Function.Surjective f) : (comapFunctor f).Full where
  map_surjective h := by
    obtain ⟨hsrc, htgt⟩ := leOfHom h
    exact ⟨homOfLE ⟨(SurjectionQuotient.comap_le_comap_iff hf).mp hsrc,
      (SurjectionQuotient.comap_le_comap_iff hf).mp htgt⟩, Subsingleton.elim _ _⟩

/-- For any map $f : I \to I'$, `comapFunctor f` is zero-cofinal. -/
theorem isZeroCofinal_comapFunctor {I : Type u} {I' : Type u'} (f : I → I') :
    (comapFunctor f).IsZeroCofinal := by
  rw [Functor.isZeroCofinal_iff_forall_hom_mem_essImage]
  intro a' b h
  obtain ⟨hsrc, _⟩ := leOfHom h
  have hb_src : b.src ≤ SurjectionQuotient.ofMap f :=
    hsrc.trans (SurjectionQuotient.comap_le_ofMap f a'.src)
  have hb_tgt : b.tgt ≤ SurjectionQuotient.ofMap f := b.tgt_le_src.trans hb_src
  refine ⟨(pushoutFunctor f).obj b, ⟨eqToIso (RelTwistedArrow.ext ?_ ?_)⟩⟩
  · change (b.src.pushoutMap f).comap f = b.src
    rw [SurjectionQuotient.comap_pushoutMap_eq_inf, inf_eq_left.mpr hb_src]
  · change (b.tgt.pushoutMap f).comap f = b.tgt
    rw [SurjectionQuotient.comap_pushoutMap_eq_inf, inf_eq_left.mpr hb_tgt]

/-- Object property $\mathrm{Tw}(I)^f \subseteq \mathrm{Tw}(I)$ of chains with $q_K \le [f]$. -/
def targetProp {I : Type u} {I' : Type u'} (f : I → I') : ObjectProperty (RelTwistedArrow I) :=
  fun a ↦ a.tgt ≤ SurjectionQuotient.ofMap f

/-- Definitional unfolding of `RelTwistedArrow.targetProp`. -/
lemma targetProp_def {I : Type u} {I' : Type u'} (f : I → I') :
    targetProp f = fun a : RelTwistedArrow I ↦ a.tgt ≤ SurjectionQuotient.ofMap f := rfl

/-- Membership characterization for `RelTwistedArrow.targetProp`:
`a.tgt ≤ SurjectionQuotient.ofMap f`. -/
@[simp, grind =]
lemma targetProp_iff {I : Type u} {I' : Type u'} (f : I → I') (a : RelTwistedArrow I) :
    targetProp f a ↔ a.tgt ≤ SurjectionQuotient.ofMap f := Iff.rfl

/-- Full subcategory $\mathrm{Tw}(I)^f$ of chains with $q_K \le [f]$. -/
abbrev TargetSubcat {I : Type u} {I' : Type u'} (f : I → I') := (targetProp f).FullSubcategory

/-- Canonical fully faithful inclusion $\mathrm{Tw}(I)^f \hookrightarrow \mathrm{Tw}(I)$. -/
def targetIncl {I : Type u} {I' : Type u'} (f : I → I') : TargetSubcat f ⥤ RelTwistedArrow I :=
  (targetProp f).ι

/-- Definitional unfolding of `RelTwistedArrow.targetIncl` as `(targetProp f).ι`. -/
lemma targetIncl_def {I : Type u} {I' : Type u'} (f : I → I') :
    targetIncl f = (targetProp f).ι := rfl

/-- Object action of `RelTwistedArrow.targetIncl` sends `a` to its underlying chain `a.obj`. -/
@[simp, grind =]
lemma targetIncl_obj {I : Type u} {I' : Type u'} (f : I → I') (a : TargetSubcat f) :
    (targetIncl f).obj a = a.obj := rfl

/-- Morphism action of `RelTwistedArrow.targetIncl` sends `h` to `h.hom`. -/
@[simp, grind =]
lemma targetIncl_map {I : Type u} {I' : Type u'} (f : I → I') {a b : TargetSubcat f} (h : a ⟶ b) :
    (targetIncl f).map h = h.hom := rfl

/-- Coreflective retraction $\beta : \mathrm{Tw}(I) \to \mathrm{Tw}(I)^f$, $(q_J, q_K) \mapsto
(q_J, q_K \sqcap [f])$. -/
@[simps]
def targetRetract {I : Type u} {I' : Type u'} (f : I → I') :
    RelTwistedArrow I ⥤ TargetSubcat f where
  obj a := ⟨⟨a.src, a.tgt ⊓ SurjectionQuotient.ofMap f, inf_le_left.trans a.tgt_le_src⟩,
    inf_le_right⟩
  map h := ObjectProperty.homMk (homOfLE ⟨(leOfHom h).1, inf_le_inf_right _ (leOfHom h).2⟩)

/-- Coreflection adjunction `targetIncl f ⊣ targetRetract f` onto $\mathrm{Tw}(I)^f$. -/
def targetAdjunction {I : Type u} {I' : Type u'} (f : I → I') : targetIncl f ⊣ targetRetract f :=
  Adjunction.mkOfUnitCounit
    ⟨⟨fun a ↦ ObjectProperty.homMk (homOfLE ⟨le_rfl, le_inf le_rfl a.2⟩),
        fun _ _ _ ↦ Subsingleton.elim _ _⟩,
      ⟨fun _ ↦ homOfLE ⟨le_rfl, inf_le_left⟩, fun _ _ _ ↦ Subsingleton.elim _ _⟩,
      by ext; exact Subsingleton.elim _ _, by ext; exact Subsingleton.elim _ _⟩

/-- Definitional unfolding of `RelTwistedArrow.targetAdjunction`. -/
lemma targetAdjunction_def {I : Type u} {I' : Type u'} (f : I → I') :
    targetAdjunction f = (Adjunction.mkOfUnitCounit
      ⟨⟨fun a ↦ ObjectProperty.homMk (homOfLE ⟨le_rfl, le_inf le_rfl a.2⟩),
          fun _ _ _ ↦ Subsingleton.elim _ _⟩,
        ⟨fun _ ↦ homOfLE ⟨le_rfl, inf_le_left⟩, fun _ _ _ ↦ Subsingleton.elim _ _⟩,
        by ext; exact Subsingleton.elim _ _, by ext; exact Subsingleton.elim _ _⟩ :
      targetIncl f ⊣ targetRetract f) := rfl

/-- Unit component of `RelTwistedArrow.targetAdjunction` at `a : TargetSubcat f`. -/
@[simp, grind =]
lemma targetAdjunction_unit_app {I : Type u} {I' : Type u'} (f : I → I') (a : TargetSubcat f) :
    (targetAdjunction f).unit.app a = (ObjectProperty.homMk (homOfLE ⟨le_rfl, le_inf le_rfl a.2⟩) :
      a ⟶ (targetRetract f).obj ((targetIncl f).obj a)) := rfl

/-- Counit component of `RelTwistedArrow.targetAdjunction` at `a : RelTwistedArrow I`. -/
@[simp, grind =]
lemma targetAdjunction_counit_app {I : Type u} {I' : Type u'} (f : I → I') (a : RelTwistedArrow I) :
    (targetAdjunction f).counit.app a =
      (homOfLE ⟨le_rfl, inf_le_left⟩ : (targetIncl f).obj ((targetRetract f).obj a) ⟶ a) := rfl

/-- Lift of `comapFunctor f` into the coreflective subcategory $\mathrm{Tw}(I)^f$. -/
@[simps!]
def comapToTarget {I : Type u} {I' : Type u'} (f : I → I') :
    RelTwistedArrow I' ⥤ TargetSubcat f :=
  (targetProp f).lift (comapFunctor f) fun a' ↦ SurjectionQuotient.comap_le_ofMap f a'.tgt

/-- Definitional unfolding of `RelTwistedArrow.comapToTarget`. -/
lemma comapToTarget_def {I : Type u} {I' : Type u'} (f : I → I') :
    comapToTarget f = (targetProp f).lift (comapFunctor f)
      (fun a' ↦ SurjectionQuotient.comap_le_ofMap f a'.tgt) := rfl

/-- Restriction $\xi^f : \mathrm{Tw}(I)^f \to \mathrm{Tw}(I')$ of `pushoutFunctor f`. -/
@[simps!]
def pushoutFromTarget {I : Type u} {I' : Type u'} (f : I → I') :
    TargetSubcat f ⥤ RelTwistedArrow I' := targetIncl f ⋙ pushoutFunctor f

/-- Definitional unfolding of `RelTwistedArrow.pushoutFromTarget`. -/
lemma pushoutFromTarget_def {I : Type u} {I' : Type u'} (f : I → I') :
    pushoutFromTarget f = targetIncl f ⋙ pushoutFunctor f := rfl

/-- Adjunction `pushoutFromTarget f ⊣ comapToTarget f` for surjective $f : I \twoheadrightarrow
I'$. -/
def pushoutTargetAdjunction {I : Type u} {I' : Type u'} {f : I → I'}
    (hf : Function.Surjective f) : pushoutFromTarget f ⊣ comapToTarget f :=
  Adjunction.mkOfUnitCounit
    ⟨⟨fun a ↦ ObjectProperty.homMk (homOfLE
        ⟨(SurjectionQuotient.comap_pushoutMap_eq_inf f a.1.src).le.trans inf_le_left,
          (inf_eq_left.mpr a.2).symm.le.trans
            (SurjectionQuotient.comap_pushoutMap_eq_inf f a.1.tgt).ge⟩),
      fun _ _ _ ↦ Subsingleton.elim _ _⟩,
     ⟨fun a' ↦ homOfLE ⟨(SurjectionQuotient.pushoutMap_comap hf a'.src).ge,
        (SurjectionQuotient.pushoutMap_comap hf a'.tgt).le⟩,
      fun _ _ _ ↦ Subsingleton.elim _ _⟩,
     by ext; exact Subsingleton.elim _ _, by ext; exact Subsingleton.elim _ _⟩

/-- Definitional unfolding of `RelTwistedArrow.pushoutTargetAdjunction`. -/
lemma pushoutTargetAdjunction_def {I : Type u} {I' : Type u'} {f : I → I'}
    (hf : Function.Surjective f) :
    pushoutTargetAdjunction hf = (Adjunction.mkOfUnitCounit
      ⟨⟨fun a ↦ ObjectProperty.homMk (homOfLE
          ⟨(SurjectionQuotient.comap_pushoutMap_eq_inf f a.1.src).le.trans inf_le_left,
            (inf_eq_left.mpr a.2).symm.le.trans
              (SurjectionQuotient.comap_pushoutMap_eq_inf f a.1.tgt).ge⟩),
        fun _ _ _ ↦ Subsingleton.elim _ _⟩,
       ⟨fun a' ↦ homOfLE ⟨(SurjectionQuotient.pushoutMap_comap hf a'.src).ge,
          (SurjectionQuotient.pushoutMap_comap hf a'.tgt).le⟩,
        fun _ _ _ ↦ Subsingleton.elim _ _⟩,
       by ext; exact Subsingleton.elim _ _, by ext; exact Subsingleton.elim _ _⟩ :
      pushoutFromTarget f ⊣ comapToTarget f) := rfl

/-- Unit component of `RelTwistedArrow.pushoutTargetAdjunction` at `a : TargetSubcat f`. -/
@[simp, grind =]
lemma pushoutTargetAdjunction_unit_app {I : Type u} {I' : Type u'} {f : I → I'}
    (hf : Function.Surjective f) (a : TargetSubcat f) :
    (pushoutTargetAdjunction hf).unit.app a = (ObjectProperty.homMk (homOfLE
      ⟨(SurjectionQuotient.comap_pushoutMap_eq_inf f a.1.src).le.trans inf_le_left,
        (inf_eq_left.mpr a.2).symm.le.trans
          (SurjectionQuotient.comap_pushoutMap_eq_inf f a.1.tgt).ge⟩) :
      a ⟶ (comapToTarget f).obj ((pushoutFromTarget f).obj a)) := rfl

/-- Counit component of `RelTwistedArrow.pushoutTargetAdjunction` at `a' : RelTwistedArrow I'`. -/
@[simp, grind =]
lemma pushoutTargetAdjunction_counit_app {I : Type u} {I' : Type u'} {f : I → I'}
    (hf : Function.Surjective f) (a' : RelTwistedArrow I') :
    (pushoutTargetAdjunction hf).counit.app a' = (homOfLE
      ⟨(SurjectionQuotient.pushoutMap_comap hf a'.src).ge,
        (SurjectionQuotient.pushoutMap_comap hf a'.tgt).le⟩ :
      (pushoutFromTarget f).obj ((comapToTarget f).obj a') ⟶ a') := rfl

/-- Along a surjection $f : I \twoheadrightarrow I'$, `comapToTarget f` is final (cofinal). -/
theorem final_comapToTarget {I : Type u} {I' : Type u'} {f : I → I'}
    (hf : Function.Surjective f) : (comapToTarget f).Final :=
  Functor.final_of_adjunction (pushoutTargetAdjunction hf)

/-- Object property $\mathrm{Tw}(I)_\phi \subseteq \mathrm{Tw}(I)$ of chains with $[\phi] \le
q_K$. -/
def factorProp {I : Type u} {I' : Type u'} (ϕ : I → I') : ObjectProperty (RelTwistedArrow I) :=
  fun a ↦ SurjectionQuotient.ofMap ϕ ≤ a.tgt

/-- Definitional unfolding of `RelTwistedArrow.factorProp`. -/
lemma factorProp_def {I : Type u} {I' : Type u'} (ϕ : I → I') :
    factorProp ϕ = fun a : RelTwistedArrow I ↦ SurjectionQuotient.ofMap ϕ ≤ a.tgt := rfl

/-- Membership characterization for `RelTwistedArrow.factorProp`:
`SurjectionQuotient.ofMap ϕ ≤ a.tgt`. -/
@[simp, grind =]
lemma factorProp_iff {I : Type u} {I' : Type u'} (ϕ : I → I') (a : RelTwistedArrow I) :
    factorProp ϕ a ↔ SurjectionQuotient.ofMap ϕ ≤ a.tgt := Iff.rfl

/-- Full subcategory $\mathrm{Tw}(I)_\phi$ of chains over $\phi : I \to I'$. -/
abbrev FactorSubcat {I : Type u} {I' : Type u'} (ϕ : I → I') := (factorProp ϕ).FullSubcategory

/-- Canonical fully faithful inclusion $\mathrm{Tw}(I)_\phi \hookrightarrow \mathrm{Tw}(I)$. -/
def factorIncl {I : Type u} {I' : Type u'} (ϕ : I → I') : FactorSubcat ϕ ⥤ RelTwistedArrow I :=
  (factorProp ϕ).ι

/-- Definitional unfolding of `RelTwistedArrow.factorIncl` as `(factorProp ϕ).ι`. -/
lemma factorIncl_def {I : Type u} {I' : Type u'} (ϕ : I → I') :
    factorIncl ϕ = (factorProp ϕ).ι := rfl

/-- Object action of `RelTwistedArrow.factorIncl` sends `a` to its underlying chain `a.obj`. -/
@[simp, grind =]
lemma factorIncl_obj {I : Type u} {I' : Type u'} (ϕ : I → I') (a : FactorSubcat ϕ) :
    (factorIncl ϕ).obj a = a.obj := rfl

/-- Morphism action of `RelTwistedArrow.factorIncl` sends `h` to `h.hom`. -/
@[simp, grind =]
lemma factorIncl_map {I : Type u} {I' : Type u'} (ϕ : I → I') {a b : FactorSubcat ϕ} (h : a ⟶ b) :
    (factorIncl ϕ).map h = h.hom := rfl

/-- Object property ${}^\phi\mathrm{Tw}(I) \subseteq \mathrm{Tw}(I)$ of chains with
$[\phi] \le q_J$. -/
def sourceFactorProp {I : Type u} {I' : Type u'} (ϕ : I → I') :
    ObjectProperty (RelTwistedArrow I) := fun a ↦ SurjectionQuotient.ofMap ϕ ≤ a.src

/-- Definitional unfolding of `RelTwistedArrow.sourceFactorProp`. -/
lemma sourceFactorProp_def {I : Type u} {I' : Type u'} (ϕ : I → I') :
    sourceFactorProp ϕ = fun a : RelTwistedArrow I ↦ SurjectionQuotient.ofMap ϕ ≤ a.src := rfl

/-- Membership characterization for `RelTwistedArrow.sourceFactorProp`:
`SurjectionQuotient.ofMap ϕ ≤ a.src`. -/
@[simp, grind =]
lemma sourceFactorProp_iff {I : Type u} {I' : Type u'} (ϕ : I → I') (a : RelTwistedArrow I) :
    sourceFactorProp ϕ a ↔ SurjectionQuotient.ofMap ϕ ≤ a.src := Iff.rfl

/-- Full subcategory ${}^\phi\mathrm{Tw}(I)$ of chains satisfying $[\phi] \le q_J$. -/
abbrev SourceFactorSubcat {I : Type u} {I' : Type u'} (ϕ : I → I') :=
  (sourceFactorProp ϕ).FullSubcategory

/-- Canonical full inclusion $j : {}^\phi\mathrm{Tw}(I) \hookrightarrow \mathrm{Tw}(I)$. -/
def sourceFactorIncl {I : Type u} {I' : Type u'} (ϕ : I → I') :
    SourceFactorSubcat ϕ ⥤ RelTwistedArrow I := (sourceFactorProp ϕ).ι

/-- Definitional unfolding of `RelTwistedArrow.sourceFactorIncl` as `(sourceFactorProp ϕ).ι`. -/
lemma sourceFactorIncl_def {I : Type u} {I' : Type u'} (ϕ : I → I') :
    sourceFactorIncl ϕ = (sourceFactorProp ϕ).ι := rfl

/-- Object action of `RelTwistedArrow.sourceFactorIncl` sends `a` to its underlying chain
`a.obj`. -/
@[simp, grind =]
lemma sourceFactorIncl_obj {I : Type u} {I' : Type u'} (ϕ : I → I') (a : SourceFactorSubcat ϕ) :
    (sourceFactorIncl ϕ).obj a = a.obj := rfl

/-- Morphism action of `RelTwistedArrow.sourceFactorIncl` sends `h` to `h.hom`. -/
@[simp, grind =]
lemma sourceFactorIncl_map {I : Type u} {I' : Type u'} (ϕ : I → I')
    {a b : SourceFactorSubcat ϕ} (h : a ⟶ b) : (sourceFactorIncl ϕ).map h = h.hom := rfl

/-- Right-adjoint retraction $j^R : \mathrm{Tw}(I) \to {}^\phi\mathrm{Tw}(I)$, $(q_J, q_K) \mapsto
(q_J \sqcup [\phi], q_K)$. -/
@[simps]
def sourceFactorRetract {I : Type u} {I' : Type u'} (ϕ : I → I') :
    RelTwistedArrow I ⥤ SourceFactorSubcat ϕ where
  obj a := ⟨⟨a.src ⊔ SurjectionQuotient.ofMap ϕ, a.tgt, a.tgt_le_src.trans le_sup_left⟩,
    le_sup_right⟩
  map h := ObjectProperty.homMk (homOfLE ⟨sup_le_sup_right (leOfHom h).1 _, (leOfHom h).2⟩)

/-- Coreflection adjunction `sourceFactorIncl ϕ ⊣ sourceFactorRetract ϕ`. -/
def sourceFactorAdjunction {I : Type u} {I' : Type u'} (ϕ : I → I') :
    sourceFactorIncl ϕ ⊣ sourceFactorRetract ϕ :=
  Adjunction.mkOfUnitCounit
    ⟨⟨fun a ↦ ObjectProperty.homMk (homOfLE ⟨sup_le le_rfl a.2, le_rfl⟩),
        fun _ _ _ ↦ Subsingleton.elim _ _⟩,
      ⟨fun _ ↦ homOfLE ⟨le_sup_left, le_rfl⟩, fun _ _ _ ↦ Subsingleton.elim _ _⟩,
      by ext; exact Subsingleton.elim _ _, by ext; exact Subsingleton.elim _ _⟩

/-- Definitional unfolding of `RelTwistedArrow.sourceFactorAdjunction`. -/
lemma sourceFactorAdjunction_def {I : Type u} {I' : Type u'} (ϕ : I → I') :
    sourceFactorAdjunction ϕ = (Adjunction.mkOfUnitCounit
      ⟨⟨fun a ↦ ObjectProperty.homMk (homOfLE ⟨sup_le le_rfl a.2, le_rfl⟩),
          fun _ _ _ ↦ Subsingleton.elim _ _⟩,
        ⟨fun _ ↦ homOfLE ⟨le_sup_left, le_rfl⟩, fun _ _ _ ↦ Subsingleton.elim _ _⟩,
        by ext; exact Subsingleton.elim _ _, by ext; exact Subsingleton.elim _ _⟩ :
      sourceFactorIncl ϕ ⊣ sourceFactorRetract ϕ) := rfl

/-- Unit component of `RelTwistedArrow.sourceFactorAdjunction` at `a : SourceFactorSubcat ϕ`. -/
@[simp, grind =]
lemma sourceFactorAdjunction_unit_app {I : Type u} {I' : Type u'} (ϕ : I → I')
    (a : SourceFactorSubcat ϕ) :
    (sourceFactorAdjunction ϕ).unit.app a =
      (ObjectProperty.homMk (homOfLE ⟨sup_le le_rfl a.2, le_rfl⟩) :
        a ⟶ (sourceFactorRetract ϕ).obj ((sourceFactorIncl ϕ).obj a)) := rfl

/-- Counit component of `RelTwistedArrow.sourceFactorAdjunction` at `a : RelTwistedArrow I`. -/
@[simp, grind =]
lemma sourceFactorAdjunction_counit_app {I : Type u} {I' : Type u'} (ϕ : I → I')
    (a : RelTwistedArrow I) :
    (sourceFactorAdjunction ϕ).counit.app a =
      (homOfLE ⟨le_sup_left, le_rfl⟩ :
        (sourceFactorIncl ϕ).obj ((sourceFactorRetract ϕ).obj a) ⟶ a) := rfl

/-- Inclusion $\mathrm{Tw}(I)_\phi \hookrightarrow {}^\phi\mathrm{Tw}(I)$ via `tgt_le_src`. -/
@[simps!]
def factorToSourceFactor {I : Type u} {I' : Type u'} (ϕ : I → I') :
    FactorSubcat ϕ ⥤ SourceFactorSubcat ϕ :=
  ObjectProperty.ιOfLE fun _ ha ↦ ha.trans (RelTwistedArrow.tgt_le_src _)

/-- Definitional unfolding of `RelTwistedArrow.factorToSourceFactor`. -/
lemma factorToSourceFactor_def {I : Type u} {I' : Type u'} (ϕ : I → I') :
    factorToSourceFactor ϕ =
      ObjectProperty.ιOfLE (fun _ ha ↦ ha.trans (RelTwistedArrow.tgt_le_src _)) := rfl

/-- Left-adjoint retraction ${}^\phi\mathrm{Tw}(I) \to \mathrm{Tw}(I)_\phi$, $(q_J, q_K) \mapsto
(q_J, q_K \sqcup [\phi])$. -/
@[simps]
def sourceFactorToFactor {I : Type u} {I' : Type u'} (ϕ : I → I') :
    SourceFactorSubcat ϕ ⥤ FactorSubcat ϕ where
  obj a := ⟨⟨a.1.src, a.1.tgt ⊔ SurjectionQuotient.ofMap ϕ, sup_le a.1.tgt_le_src a.2⟩,
    le_sup_right⟩
  map h := ObjectProperty.homMk (homOfLE ⟨(leOfHom h.hom).1, sup_le_sup_right (leOfHom h.hom).2 _⟩)

/-- Adjunction `sourceFactorToFactor ϕ ⊣ factorToSourceFactor ϕ`. -/
def factorSourceFactorAdjunction {I : Type u} {I' : Type u'} (ϕ : I → I') :
    sourceFactorToFactor ϕ ⊣ factorToSourceFactor ϕ :=
  Adjunction.mkOfUnitCounit
    ⟨⟨fun _ ↦ ObjectProperty.homMk (homOfLE ⟨le_rfl, le_sup_left⟩),
        fun _ _ _ ↦ Subsingleton.elim _ _⟩,
      ⟨fun a ↦ ObjectProperty.homMk (homOfLE ⟨le_rfl, sup_le le_rfl a.2⟩),
        fun _ _ _ ↦ Subsingleton.elim _ _⟩,
      by ext; exact Subsingleton.elim _ _, by ext; exact Subsingleton.elim _ _⟩

/-- Definitional unfolding of `RelTwistedArrow.factorSourceFactorAdjunction`. -/
lemma factorSourceFactorAdjunction_def {I : Type u} {I' : Type u'} (ϕ : I → I') :
    factorSourceFactorAdjunction ϕ = (Adjunction.mkOfUnitCounit
      ⟨⟨fun _ ↦ ObjectProperty.homMk (homOfLE ⟨le_rfl, le_sup_left⟩),
          fun _ _ _ ↦ Subsingleton.elim _ _⟩,
        ⟨fun a ↦ ObjectProperty.homMk (homOfLE ⟨le_rfl, sup_le le_rfl a.2⟩),
          fun _ _ _ ↦ Subsingleton.elim _ _⟩,
        by ext; exact Subsingleton.elim _ _, by ext; exact Subsingleton.elim _ _⟩ :
      sourceFactorToFactor ϕ ⊣ factorToSourceFactor ϕ) := rfl

/-- Unit component of `RelTwistedArrow.factorSourceFactorAdjunction` at
`a : SourceFactorSubcat ϕ`. -/
@[simp, grind =]
lemma factorSourceFactorAdjunction_unit_app {I : Type u} {I' : Type u'} (ϕ : I → I')
    (a : SourceFactorSubcat ϕ) :
    (factorSourceFactorAdjunction ϕ).unit.app a =
      (ObjectProperty.homMk (homOfLE ⟨le_rfl, le_sup_left⟩) :
        a ⟶ (factorToSourceFactor ϕ).obj ((sourceFactorToFactor ϕ).obj a)) := rfl

/-- Counit component of `RelTwistedArrow.factorSourceFactorAdjunction` at
`a : FactorSubcat ϕ`. -/
@[simp, grind =]
lemma factorSourceFactorAdjunction_counit_app {I : Type u} {I' : Type u'} (ϕ : I → I')
    (a : FactorSubcat ϕ) :
    (factorSourceFactorAdjunction ϕ).counit.app a =
      (ObjectProperty.homMk (homOfLE ⟨le_rfl, sup_le le_rfl a.2⟩) :
        (sourceFactorToFactor ϕ).obj ((factorToSourceFactor ϕ).obj a) ⟶ a) := rfl

/-- The inclusion $\mathrm{Tw}(I)_\phi \hookrightarrow {}^\phi\mathrm{Tw}(I)$ is final (cofinal). -/
theorem final_factorToSourceFactor {I : Type u} {I' : Type u'} (ϕ : I → I') :
    (factorToSourceFactor ϕ).Final :=
  Functor.final_of_adjunction (factorSourceFactorAdjunction ϕ)

/-- The full embedding `factorIncl ϕ` $\mathrm{Tw}(I)_\phi \hookrightarrow \mathrm{Tw}(I)$ is
zero-cofinal. -/
theorem isZeroCofinal_factorIncl {I : Type u} {I' : Type u'} (ϕ : I → I') :
    (factorIncl ϕ).IsZeroCofinal := by
  rw [Functor.isZeroCofinal_iff_forall_hom_mem_essImage]
  exact fun a b h ↦ ⟨⟨b, a.2.trans (leOfHom h).2⟩, ⟨Iso.refl _⟩⟩

/-- Fiber type $I_{i'} = \{i \in I \mid \phi(i) = i'\}$ of $\phi : I \to I'$ over $i' \in I'$. -/
abbrev MapFiber {I : Type u} {I' : Type u'} (ϕ : I → I') (i' : I') : Type u :=
  {i : I // ϕ i = i'}

/-- Fiberwise pullback functor $\nu : \mathrm{Tw}(I) \to \prod_{i' \in I'} \mathrm{Tw}(I_{i'})$. -/
@[simps]
def fiberProjFunctor {I : Type u} {I' : Type u'} (ϕ : I → I') :
    RelTwistedArrow I ⥤ ∀ i' : I', RelTwistedArrow (MapFiber ϕ i') where
  obj a i' := (comapFunctor (Subtype.val : MapFiber ϕ i' → I)).obj a
  map h i' := (comapFunctor (Subtype.val : MapFiber ϕ i' → I)).map h

/-- Surjection class on $I$ glued from classes on the fibers of $\phi : I \to I'$. -/
def glueFiberQuotient {I : Type u} {I' : Type u'} (ϕ : I → I')
    (q : ∀ i' : I', SurjectionQuotient (MapFiber ϕ i')) : SurjectionQuotient I :=
  SurjectionQuotient.ofSetoid
    ⟨fun i₁ i₂ ↦ ∃ (i' : I') (h₁ : ϕ i₁ = i') (h₂ : ϕ i₂ = i'),
        (q i').toSetoid ⟨i₁, h₁⟩ ⟨i₂, h₂⟩,
      ⟨fun i ↦ ⟨ϕ i, rfl, rfl, (q (ϕ i)).toSetoid.refl' _⟩,
        fun ⟨i', h₁, h₂, hr⟩ ↦ ⟨i', h₂, h₁, (q i').toSetoid.symm' hr⟩,
        fun ⟨i', h₁, h₂, hr₁₂⟩ ⟨_, k₂, k₃, hr₂₃⟩ ↦ by
          cases h₂.symm.trans k₂; exact ⟨i', h₁, k₃, (q i').toSetoid.trans' hr₁₂ hr₂₃⟩⟩⟩

/-- Definitional unfolding of `RelTwistedArrow.glueFiberQuotient`. -/
lemma glueFiberQuotient_def {I : Type u} {I' : Type u'} (ϕ : I → I')
    (q : ∀ i' : I', SurjectionQuotient (MapFiber ϕ i')) :
    glueFiberQuotient ϕ q = SurjectionQuotient.ofSetoid
      ⟨fun i₁ i₂ ↦ ∃ (i' : I') (h₁ : ϕ i₁ = i') (h₂ : ϕ i₂ = i'),
          (q i').toSetoid ⟨i₁, h₁⟩ ⟨i₂, h₂⟩,
        ⟨fun i ↦ ⟨ϕ i, rfl, rfl, (q (ϕ i)).toSetoid.refl' _⟩,
          fun ⟨i', h₁, h₂, hr⟩ ↦ ⟨i', h₂, h₁, (q i').toSetoid.symm' hr⟩,
          fun ⟨i', h₁, h₂, hr₁₂⟩ ⟨_, k₂, k₃, hr₂₃⟩ ↦ by
            cases h₂.symm.trans k₂; exact ⟨i', h₁, k₃, (q i').toSetoid.trans' hr₁₂ hr₂₃⟩⟩⟩ := rfl

/-- Two elements `i₁, i₂ : I` are related in `glueFiberQuotient ϕ q` if and only if they lie in a
common fiber `MapFiber ϕ i'` and are related by `(q i').toSetoid`. -/
@[simp]
lemma toSetoid_glueFiberQuotient_rel {I : Type u} {I' : Type u'} (ϕ : I → I')
    (q : ∀ i' : I', SurjectionQuotient (MapFiber ϕ i')) (i₁ i₂ : I) :
    (glueFiberQuotient ϕ q).toSetoid i₁ i₂ ↔
      ∃ (i' : I') (h₁ : ϕ i₁ = i') (h₂ : ϕ i₂ = i'), (q i').toSetoid ⟨i₁, h₁⟩ ⟨i₂, h₂⟩ := by
  rw [glueFiberQuotient_def, SurjectionQuotient.toSetoid_ofSetoid]; rfl

/-- Any quotient glued from fiber quotients along $\phi$ refines `SurjectionQuotient.ofMap ϕ`. -/
lemma ofMap_le_glueFiberQuotient {I : Type u} {I' : Type u'} (ϕ : I → I')
    (q : ∀ i' : I', SurjectionQuotient (MapFiber ϕ i')) :
    SurjectionQuotient.ofMap ϕ ≤ glueFiberQuotient ϕ q := by
  rw [SurjectionQuotient.le_iff_toSetoid_le]
  intro i₁ i₂ hrel
  obtain ⟨_, h₁, h₂, _⟩ := (toSetoid_glueFiberQuotient_rel ϕ q i₁ i₂).mp hrel
  exact (SurjectionQuotient.toSetoid_ofMap_rel ϕ i₁ i₂).mpr (h₁.trans h₂.symm)

/-- Gluing fiber quotients via `RelTwistedArrow.glueFiberQuotient` is pointwise monotone. -/
lemma glueFiberQuotient_mono {I : Type u} {I' : Type u'} (ϕ : I → I')
    {q₁ q₂ : ∀ i' : I', SurjectionQuotient (MapFiber ϕ i')}
    (h : ∀ i' : I', q₁ i' ≤ q₂ i') : glueFiberQuotient ϕ q₁ ≤ glueFiberQuotient ϕ q₂ := by
  rw [SurjectionQuotient.le_iff_toSetoid_le]
  intro i₁ i₂ hrel
  obtain ⟨i', h₁, h₂, hr⟩ := (toSetoid_glueFiberQuotient_rel ϕ q₂ i₁ i₂).mp hrel
  exact (toSetoid_glueFiberQuotient_rel ϕ q₁ i₁ i₂).mpr
    ⟨i', h₁, h₂, (SurjectionQuotient.le_iff_toSetoid_le.mp (h i')) hr⟩

/-- Pulling `glueFiberQuotient ϕ q` back to the fiber `MapFiber ϕ i'` recovers `q i'`. -/
@[simp]
lemma comap_glueFiberQuotient {I : Type u} {I' : Type u'} (ϕ : I → I')
    (q : ∀ i' : I', SurjectionQuotient (MapFiber ϕ i')) (i' : I') :
    SurjectionQuotient.comap (Subtype.val : MapFiber ϕ i' → I) (glueFiberQuotient ϕ q) = q i' := by
  apply SurjectionQuotient.ext; ext ⟨x, hx⟩ ⟨y, hy⟩
  rw [SurjectionQuotient.toSetoid_comap, Setoid.comap_rel, toSetoid_glueFiberQuotient_rel]
  exact ⟨fun ⟨_, h₁, _, hr⟩ ↦ by cases h₁.symm.trans hx; exact hr, fun hr ↦ ⟨i', hx, hy, hr⟩⟩

/-- Gluing the fiberwise pullbacks of a surjection quotient `q` with `ofMap ϕ ≤ q` recovers `q`. -/
lemma glueFiberQuotient_comap {I : Type u} {I' : Type u'} (ϕ : I → I')
    {q : SurjectionQuotient I} (hq : SurjectionQuotient.ofMap ϕ ≤ q) :
    glueFiberQuotient ϕ (fun _ ↦ SurjectionQuotient.comap Subtype.val q) = q := by
  apply SurjectionQuotient.ext; ext i₁ i₂
  rw [toSetoid_glueFiberQuotient_rel]
  refine ⟨fun ⟨_, _, _, hr⟩ ↦ by rwa [SurjectionQuotient.toSetoid_comap, Setoid.comap_rel] at hr,
    fun hr ↦ ?_⟩
  have hϕ : ϕ i₁ = ϕ i₂ :=
    (SurjectionQuotient.toSetoid_ofMap_rel ϕ i₁ i₂).mp
      ((SurjectionQuotient.le_iff_toSetoid_le.mp hq) hr)
  refine ⟨ϕ i₁, rfl, hϕ.symm, ?_⟩
  rw [SurjectionQuotient.toSetoid_comap]; exact hr

/-- Inverse functor $\prod_{i' \in I'} \mathrm{Tw}(I_{i'}) \to \mathrm{Tw}(I)_\phi$ gluing fiber
chains. -/
@[simps!]
def fiberGlueFunctor {I : Type u} {I' : Type u'} (ϕ : I → I') :
    (∀ i' : I', RelTwistedArrow (MapFiber ϕ i')) ⥤ FactorSubcat ϕ where
  obj F := ⟨⟨glueFiberQuotient ϕ (fun i' ↦ (F i').src), glueFiberQuotient ϕ (fun i' ↦ (F i').tgt),
    glueFiberQuotient_mono ϕ (fun i' ↦ (F i').tgt_le_src)⟩,
    ofMap_le_glueFiberQuotient ϕ (fun i' ↦ (F i').tgt)⟩
  map h := ObjectProperty.homMk (homOfLE
    ⟨glueFiberQuotient_mono ϕ (fun i' ↦ (leOfHom (h i')).1),
      glueFiberQuotient_mono ϕ (fun i' ↦ (leOfHom (h i')).2)⟩)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- Equivalence $\mathrm{Tw}(I)_\phi \simeq \prod_{i' \in I'} \mathrm{Tw}(I_{i'})$ over fibers of
$\phi$. -/
@[simps!]
def fiberEquivalence {I : Type u} {I' : Type u'} (ϕ : I → I') :
    FactorSubcat ϕ ≌ ∀ i' : I', RelTwistedArrow (MapFiber ϕ i') where
  functor := factorIncl ϕ ⋙ fiberProjFunctor ϕ
  inverse := fiberGlueFunctor ϕ
  unitIso := NatIso.ofComponents
    (fun a ↦ (factorProp ϕ).isoMk (eqToIso (RelTwistedArrow.ext
      (glueFiberQuotient_comap ϕ (a.2.trans a.1.tgt_le_src)).symm
      (glueFiberQuotient_comap ϕ a.2).symm)))
    (fun _ ↦ Subsingleton.elim _ _)
  counitIso := NatIso.ofComponents
    (fun F ↦ eqToIso (funext fun i' ↦ RelTwistedArrow.ext
      (comap_glueFiberQuotient ϕ (fun j' ↦ (F j').src) i')
      (comap_glueFiberQuotient ϕ (fun j' ↦ (F j').tgt) i')))
    (fun _ ↦ funext fun _ ↦ Subsingleton.elim _ _)

end RelTwistedArrow

end RelTwistedArrowFiber

end CategoryTheory
