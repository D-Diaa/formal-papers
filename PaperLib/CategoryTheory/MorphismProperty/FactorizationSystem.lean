module

public import PaperLib.CategoryTheory.MorphismProperty.UniqueLifting
public import PaperLib.CategoryTheory.MorphismProperty.OrthogonalFactorization
public import PaperLib.CategoryTheory.RegularCategory.ProperFactorization
public import Mathlib.Basic.Finite.Defs
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Monad.Algebra

/-!
# Coalgebra Lifting of Factorisation Systems, Abstract Paths, and Open Morphisms

Building on the canonical unique lifting (`CategoryTheory.HasUniqueLiftingProperty`), orthogonal
factorisation system (`CategoryTheory.MorphismProperty.IsOrthogonalFactorization`), and proper
factorisation system (`PaperLib.CategoryTheory.MorphismProperty.IsProperFactorization`) APIs,
this module develops:

- coequalizer and equalizer containment for proper factorisation systems;
- lifting orthogonal and proper factorisation systems along a comonad preserving the right class
  to its Eilenberg–Moore category of coalgebras;
- the categorical notions of `M`-subobject preorder, abstract paths, pathwise embeddings, open
  morphisms, and open pathwise-embedding spans.

## Main definitions

* `CategoryTheory.MorphismProperty.MSubobjectLE`,
  `CategoryTheory.MorphismProperty.MSubobjectEquiv`,
  `CategoryTheory.MorphismProperty.MSubobjectSetoid`: preorder and equivalence on `M`-subobjects.
* `CategoryTheory.MorphismProperty.IsAbstractPath`: an object whose `M`-subobjects form a finite
  total order up to isomorphism.
* `CategoryTheory.MorphismProperty.IsPathwiseEmbedding`: a morphism preserving `M`-embeddings from
  abstract paths.
* `CategoryTheory.MorphismProperty.IsOpenMorphism`: a morphism having path lifting for `M`-morphisms
  between abstract paths.
* `CategoryTheory.Comonad.OpenPathwiseEmbeddingSpan`: existence of a span of open pathwise
  embeddings between cofree coalgebras.

## Main results

* `CategoryTheory.MorphismProperty.IsProperFactorization.mem_left_of_isColimit_cofork` and
  `CategoryTheory.MorphismProperty.IsProperFactorization.mem_right_of_isLimit_fork`: in a proper
  factorisation system `(E, M)`, every coequalizer projection lies in `E` and every equalizer
  inclusion lies in `M`.
* `CategoryTheory.Comonad.isOrthogonalFactorization_coalgebra` and
  `CategoryTheory.Comonad.isProperFactorization_coalgebra`: lifting an orthogonal (resp. proper)
  factorisation system from `C` to `G.Coalgebra` whenever `G` preserves `M`.
* `CategoryTheory.MorphismProperty.IsOpenMorphism.comp`: composition of open morphisms in a proper
  factorisation system.
* `CategoryTheory.Comonad.isProperFactorization_id_coalgebra_type`: concrete witness lifting the
  `(epimorphisms, monomorphisms)` proper factorisation system on `Type u` to coalgebras of the
  identity comonad.
-/

@[expose] public section

universe u v

namespace CategoryTheory

namespace MorphismProperty

open PaperLib.CategoryTheory.MorphismProperty (IsProperFactorization)

section ProperRegularMorphisms

variable {C : Type u} [Category.{v} C] {E M : MorphismProperty C}

/-- In a proper factorisation system `(E, M)`, every regular epimorphism (coequalizer projection)
belongs to `E`. -/
theorem IsProperFactorization.mem_left_of_isColimit_cofork [IsProperFactorization E M]
    {X Y : C} {f g : X ⟶ Y} {c : Limits.Cofork f g} (hc : Limits.IsColimit c) : E c.π := by
  have : HasFactorization E M := inferInstance
  obtain ⟨d⟩ := HasFactorization.nonempty_mapFactorizationData (W₁ := E) (W₂ := M) c.π
  have : Epi d.i := IsProperFactorization.epi_of_mem_left (W₁ := E) (W₂ := M) d.hi
  have : Mono d.p := IsProperFactorization.mono_of_mem_right (W₁ := E) (W₂ := M) d.hp
  have hfe : f ≫ d.i = g ≫ d.i := by
    apply (cancel_mono d.p).mp
    rw [Category.assoc, Category.assoc, d.fac]
    exact c.condition
  let s : c.pt ⟶ d.Z := Limits.Cofork.IsColimit.desc hc d.i hfe
  have hπs : c.π ≫ s = d.i := Limits.Cofork.IsColimit.π_desc' hc d.i hfe
  have hps : d.p ≫ s = 𝟙 d.Z := by
    apply (cancel_epi d.i).mp
    rw [← Category.assoc, d.fac, hπs, Category.comp_id]
  have hsp : s ≫ d.p = 𝟙 c.pt := by
    apply Limits.Cofork.IsColimit.hom_ext hc
    rw [← Category.assoc, hπs, d.fac, Category.comp_id]
  have hpIso : IsIso d.p := ⟨⟨s, hps, hsp⟩⟩
  rw [← d.fac]
  have : E.IsMultiplicative := IsOrthogonalFactorization.isMultiplicative_left E M
  exact E.comp_mem d.i d.p d.hi (IsOrthogonalFactorization.isomorphisms_le_left E M d.p hpIso)

/-- In a proper factorisation system `(E, M)`, every regular monomorphism (equalizer inclusion)
belongs to `M`. -/
theorem IsProperFactorization.mem_right_of_isLimit_fork [IsProperFactorization E M]
    {X Y : C} {f g : X ⟶ Y} {c : Limits.Fork f g} (hc : Limits.IsLimit c) : M c.ι := by
  have : HasFactorization E M := inferInstance
  obtain ⟨d⟩ := HasFactorization.nonempty_mapFactorizationData (W₁ := E) (W₂ := M) c.ι
  have : Epi d.i := IsProperFactorization.epi_of_mem_left (W₁ := E) (W₂ := M) d.hi
  have : Mono d.p := IsProperFactorization.mono_of_mem_right (W₁ := E) (W₂ := M) d.hp
  have hpf : d.p ≫ f = d.p ≫ g := by
    apply (cancel_epi d.i).mp
    rw [← Category.assoc, ← Category.assoc, d.fac]
    exact c.condition
  let s : d.Z ⟶ c.pt := Limits.Fork.IsLimit.lift hc d.p hpf
  have hsι : s ≫ c.ι = d.p := Limits.Fork.IsLimit.lift_ι' hc d.p hpf
  have hsi : s ≫ d.i = 𝟙 d.Z := by
    apply (cancel_mono d.p).mp
    rw [Category.assoc, d.fac, hsι, Category.id_comp]
  have his : d.i ≫ s = 𝟙 c.pt := by
    apply Limits.Fork.IsLimit.hom_ext hc
    rw [Category.assoc, hsι, d.fac, Category.id_comp]
  have hiIso : IsIso d.i := ⟨⟨s, his, hsi⟩⟩
  rw [← d.fac]
  have : M.IsMultiplicative := IsOrthogonalFactorization.isMultiplicative_right E M
  exact M.comp_mem d.i d.p (IsOrthogonalFactorization.isomorphisms_le_right E M d.i hiIso) d.hp

end ProperRegularMorphisms

section AbstractPathsAndOpenMorphisms

variable {C : Type u} [Category.{v} C]

/-- Preorder on `M`-subobjects of `X`: `(P, m₁) ≤ (Q, m₂)` if `m₁` factors through `m₂`. -/
def MSubobjectLE (M : MorphismProperty C) {X : C}
    (a b : Σ P : C, { m : P ⟶ X // M m }) : Prop :=
  ∃ h : a.1 ⟶ b.1, h ≫ b.2.1 = a.2.1

/-- Unfolding identity for `MSubobjectLE`. -/
theorem mSubobjectLE_def (M : MorphismProperty C) {X : C}
    (a b : Σ P : C, { m : P ⟶ X // M m }) :
    MSubobjectLE M a b = (∃ h : a.1 ⟶ b.1, h ≫ b.2.1 = a.2.1) :=
  rfl

/-- Characterization of `MSubobjectLE`. -/
theorem mSubobjectLE_iff (M : MorphismProperty C) {X : C}
    {a b : Σ P : C, { m : P ⟶ X // M m }} :
    MSubobjectLE M a b ↔ ∃ h : a.1 ⟶ b.1, h ≫ b.2.1 = a.2.1 :=
  Iff.rfl

/-- Reflexivity of `MSubobjectLE`. -/
@[simp]
theorem mSubobjectLE_refl (M : MorphismProperty C) {X : C}
    (a : Σ P : C, { m : P ⟶ X // M m }) : MSubobjectLE M a a :=
  ⟨𝟙 a.1, Category.id_comp a.2.1⟩

/-- Transitivity of `MSubobjectLE`. -/
theorem mSubobjectLE_trans {M : MorphismProperty C} {X : C}
    {a b c : Σ P : C, { m : P ⟶ X // M m }}
    (hab : MSubobjectLE M a b) (hbc : MSubobjectLE M b c) : MSubobjectLE M a c := by
  obtain ⟨h₁, hh₁⟩ := hab
  obtain ⟨h₂, hh₂⟩ := hbc
  exact ⟨h₁ ≫ h₂, by rw [Category.assoc, hh₂, hh₁]⟩

/-- Equivalence of `M`-subobjects of `X`: mutual factorisation. -/
def MSubobjectEquiv (M : MorphismProperty C) {X : C}
    (a b : Σ P : C, { m : P ⟶ X // M m }) : Prop :=
  MSubobjectLE M a b ∧ MSubobjectLE M b a

/-- Unfolding identity for `MSubobjectEquiv`. -/
theorem mSubobjectEquiv_def (M : MorphismProperty C) {X : C}
    (a b : Σ P : C, { m : P ⟶ X // M m }) :
    MSubobjectEquiv M a b = (MSubobjectLE M a b ∧ MSubobjectLE M b a) :=
  rfl

/-- Characterization of `MSubobjectEquiv`. -/
theorem mSubobjectEquiv_iff (M : MorphismProperty C) {X : C}
    {a b : Σ P : C, { m : P ⟶ X // M m }} :
    MSubobjectEquiv M a b ↔ MSubobjectLE M a b ∧ MSubobjectLE M b a :=
  Iff.rfl

/-- Reflexivity of `MSubobjectEquiv`. -/
@[simp]
theorem mSubobjectEquiv_refl (M : MorphismProperty C) {X : C}
    (a : Σ P : C, { m : P ⟶ X // M m }) : MSubobjectEquiv M a a :=
  ⟨mSubobjectLE_refl M a, mSubobjectLE_refl M a⟩

/-- The setoid of `M`-subobjects of `X` under mutual factorisation equivalence. -/
def MSubobjectSetoid (M : MorphismProperty C) (X : C) :
    Setoid (Σ P : C, { m : P ⟶ X // M m }) where
  r := MSubobjectEquiv M
  iseqv :=
    { refl := mSubobjectEquiv_refl M
      symm := fun h ↦ ⟨h.2, h.1⟩
      trans := fun h₁ h₂ ↦ ⟨mSubobjectLE_trans h₁.1 h₂.1, mSubobjectLE_trans h₂.2 h₁.2⟩ }

/-- Relation characterization for `MSubobjectSetoid`. -/
@[simp]
theorem mSubobjectSetoid_r (M : MorphismProperty C) (X : C)
    (a b : Σ P : C, { m : P ⟶ X // M m }) :
    (MSubobjectSetoid M X).r a b ↔ MSubobjectEquiv M a b :=
  Iff.rfl

/-- An object `X` is an abstract path (relative to `M`) if its `M`-subobjects are pairwise
comparable under `MSubobjectLE` and there are only finitely many equivalence classes of
`M`-subobjects. -/
def IsAbstractPath (M : MorphismProperty C) (X : C) : Prop :=
  (∀ a b : Σ P : C, { m : P ⟶ X // M m }, MSubobjectLE M a b ∨ MSubobjectLE M b a) ∧
    Finite (Quotient (MSubobjectSetoid M X))

/-- Unfolding identity for `IsAbstractPath`. -/
theorem isAbstractPath_def (M : MorphismProperty C) (X : C) :
    IsAbstractPath M X =
      ((∀ a b : Σ P : C, { m : P ⟶ X // M m }, MSubobjectLE M a b ∨ MSubobjectLE M b a) ∧
        Finite (Quotient (MSubobjectSetoid M X))) :=
  rfl

/-- Characterization of `IsAbstractPath`. -/
theorem isAbstractPath_iff (M : MorphismProperty C) (X : C) :
    IsAbstractPath M X ↔
      (∀ a b : Σ P : C, { m : P ⟶ X // M m }, MSubobjectLE M a b ∨ MSubobjectLE M b a) ∧
        Finite (Quotient (MSubobjectSetoid M X)) :=
  Iff.rfl

/-- A morphism `f : X ⟶ Y` is a pathwise embedding (relative to `M` and path predicate `IsPath`)
if postcomposition with `f` sends every `M`-morphism from a path object into `X` to an
`M`-morphism into `Y`. -/
def IsPathwiseEmbedding (M : MorphismProperty C) (IsPath : C → Prop)
    {X Y : C} (f : X ⟶ Y) : Prop :=
  ∀ ⦃P : C⦄, IsPath P → ∀ (e : P ⟶ X), M e → M (e ≫ f)

/-- Unfolding identity for `IsPathwiseEmbedding`. -/
theorem isPathwiseEmbedding_def (M : MorphismProperty C) (IsPath : C → Prop)
    {X Y : C} (f : X ⟶ Y) :
    IsPathwiseEmbedding M IsPath f =
      (∀ ⦃P : C⦄, IsPath P → ∀ (e : P ⟶ X), M e → M (e ≫ f)) :=
  rfl

/-- Characterization of `IsPathwiseEmbedding`. -/
theorem isPathwiseEmbedding_iff (M : MorphismProperty C) (IsPath : C → Prop)
    {X Y : C} {f : X ⟶ Y} :
    IsPathwiseEmbedding M IsPath f ↔
      ∀ ⦃P : C⦄, IsPath P → ∀ (e : P ⟶ X), M e → M (e ≫ f) :=
  Iff.rfl

/-- Every identity morphism is a pathwise embedding. -/
@[simp]
theorem IsPathwiseEmbedding.id (M : MorphismProperty C) (IsPath : C → Prop) (X : C) :
    IsPathwiseEmbedding M IsPath (𝟙 X) := by
  intro P _ e he
  simpa only [Category.comp_id] using he

/-- Pathwise embeddings are closed under composition. -/
theorem IsPathwiseEmbedding.comp {M : MorphismProperty C} {IsPath : C → Prop}
    {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsPathwiseEmbedding M IsPath f) (hg : IsPathwiseEmbedding M IsPath g) :
    IsPathwiseEmbedding M IsPath (f ≫ g) := by
  intro P hP e he
  rw [← Category.assoc]
  exact hg hP (e ≫ f) (hf hP e he)

/-- If `M` is stable under composition, then every `M`-morphism is a pathwise embedding. -/
theorem IsPathwiseEmbedding.of_M {M : MorphismProperty C} [M.IsStableUnderComposition]
    {IsPath : C → Prop} {X Y : C} {f : X ⟶ Y} (hf : M f) :
    IsPathwiseEmbedding M IsPath f :=
  fun _ _ e he ↦ M.comp_mem e f he hf

/-- If `M` respects isomorphisms, then every isomorphism is a pathwise embedding. -/
theorem IsPathwiseEmbedding.of_isIso {M : MorphismProperty C} [M.RespectsIso]
    {IsPath : C → Prop} {X Y : C} (f : X ⟶ Y) [IsIso f] :
    IsPathwiseEmbedding M IsPath f :=
  fun _ _ e he ↦
    MorphismProperty.RespectsRight.postcomp (Q := isomorphisms C) f inferInstance e he

/-- A morphism `f : X ⟶ Y` is open (relative to `M` and path predicate `IsPath`) if every
commutative square from an `M`-morphism `i : P ⟶ Q` between path objects to `f` whose top and
bottom maps lie in `M` admits a diagonal lift. -/
def IsOpenMorphism (M : MorphismProperty C) (IsPath : C → Prop)
    {X Y : C} (f : X ⟶ Y) : Prop :=
  ∀ ⦃P Q : C⦄, IsPath P → IsPath Q →
    ∀ (i : P ⟶ Q) (e₀ : P ⟶ X) (e₁ : Q ⟶ Y),
      M i → M e₀ → M e₁ → e₀ ≫ f = i ≫ e₁ →
      ∃ d : Q ⟶ X, i ≫ d = e₀ ∧ d ≫ f = e₁

/-- Unfolding identity for `IsOpenMorphism`. -/
theorem isOpenMorphism_def (M : MorphismProperty C) (IsPath : C → Prop)
    {X Y : C} (f : X ⟶ Y) :
    IsOpenMorphism M IsPath f =
      (∀ ⦃P Q : C⦄, IsPath P → IsPath Q →
        ∀ (i : P ⟶ Q) (e₀ : P ⟶ X) (e₁ : Q ⟶ Y),
          M i → M e₀ → M e₁ → e₀ ≫ f = i ≫ e₁ →
          ∃ d : Q ⟶ X, i ≫ d = e₀ ∧ d ≫ f = e₁) :=
  rfl

/-- Characterization of `IsOpenMorphism`. -/
theorem isOpenMorphism_iff (M : MorphismProperty C) (IsPath : C → Prop)
    {X Y : C} {f : X ⟶ Y} :
    IsOpenMorphism M IsPath f ↔
      ∀ ⦃P Q : C⦄, IsPath P → IsPath Q →
        ∀ (i : P ⟶ Q) (e₀ : P ⟶ X) (e₁ : Q ⟶ Y),
          M i → M e₀ → M e₁ → e₀ ≫ f = i ≫ e₁ →
          ∃ d : Q ⟶ X, i ≫ d = e₀ ∧ d ≫ f = e₁ :=
  Iff.rfl

/-- Every identity morphism is open. -/
@[simp]
theorem IsOpenMorphism.id (M : MorphismProperty C) (IsPath : C → Prop) (X : C) :
    IsOpenMorphism M IsPath (𝟙 X) := by
  intro P Q _ _ i e₀ e₁ _ _ _ sq
  refine ⟨e₁, ?_, Category.comp_id e₁⟩
  simpa only [Category.comp_id] using sq.symm

/-- Every isomorphism is open. -/
theorem IsOpenMorphism.of_isIso (M : MorphismProperty C) (IsPath : C → Prop)
    {X Y : C} (f : X ⟶ Y) [IsIso f] :
    IsOpenMorphism M IsPath f := by
  intro P Q _ _ i e₀ e₁ _ _ _ sq
  refine ⟨e₁ ≫ inv f, ?_, by simp⟩
  rw [← Category.assoc, ← sq, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

/-- In a proper factorisation system `(E, M)`, open morphisms are closed under composition. -/
theorem IsOpenMorphism.comp {E M : MorphismProperty C}
    [IsProperFactorization E M] {IsPath : C → Prop}
    {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsOpenMorphism M IsPath f) (hg : IsOpenMorphism M IsPath g) :
    IsOpenMorphism M IsPath (f ≫ g) := by
  have : M.IsMultiplicative := IsOrthogonalFactorization.isMultiplicative_right E M
  intro P Q hP hQ i e₀ e₁ hi he₀ he₁ sq
  have hcompM : M ((e₀ ≫ f) ≫ g) := by
    rw [Category.assoc, sq]
    exact M.comp_mem i e₁ hi he₁
  have he₀f : M (e₀ ≫ f) := IsProperFactorization.of_comp_right (W₁ := E) (W₂ := M) hcompM
  have sq₁ : (e₀ ≫ f) ≫ g = i ≫ e₁ := by
    rw [Category.assoc]
    exact sq
  obtain ⟨d₁, hd₁l, hd₁r⟩ := hg hP hQ i (e₀ ≫ f) e₁ hi he₀f he₁ sq₁
  have hd₁M : M d₁ := IsProperFactorization.of_comp_right (W₁ := E) (W₂ := M) (hd₁r.symm ▸ he₁)
  obtain ⟨d, hdl, hdr⟩ := hf hP hQ i e₀ d₁ hi he₀ hd₁M hd₁l.symm
  exact ⟨d, hdl, by rw [← Category.assoc, hdr, hd₁r]⟩

end AbstractPathsAndOpenMorphisms

end MorphismProperty

namespace Comonad

section CoalgebraLifting

open PaperLib.CategoryTheory.MorphismProperty (IsProperFactorization isProperFactorization_iff)

variable {C : Type u} [Category.{v} C]

/-- Lifting an orthogonal factorisation system `(E, M)` from `C` to the Eilenberg–Moore category
`G.Coalgebra` whenever the comonad `G` preserves `M`-morphisms. -/
theorem isOrthogonalFactorization_coalgebra {G : Comonad C} {E M : MorphismProperty C}
    [MorphismProperty.IsOrthogonalFactorization E M]
    (hM : ∀ ⦃X Y : C⦄ {m : X ⟶ Y}, M m → M (G.map m)) :
    MorphismProperty.IsOrthogonalFactorization
      (E.inverseImage G.forget) (M.inverseImage G.forget) := by
  have : E.IsMultiplicative := MorphismProperty.IsOrthogonalFactorization.isMultiplicative_left E M
  have : M.IsMultiplicative :=
    MorphismProperty.IsOrthogonalFactorization.isMultiplicative_right E M
  have : (E.inverseImage G.forget).IsStableUnderComposition :=
    { comp_mem := fun f g hf hg ↦ by
        change E (G.forget.map (f ≫ g))
        rw [G.forget.map_comp]
        exact E.comp_mem _ _ hf hg }
  have : (M.inverseImage G.forget).IsStableUnderComposition :=
    { comp_mem := fun f g hf hg ↦ by
        change M (G.forget.map (f ≫ g))
        rw [G.forget.map_comp]
        exact M.comp_mem _ _ hf hg }
  have hFactor : MorphismProperty.HasFactorization
      (E.inverseImage G.forget) (M.inverseImage G.forget) :=
    { nonempty_mapFactorizationData := fun {A B} f ↦ by
        obtain ⟨d⟩ :=
          MorphismProperty.HasFactorization.nonempty_mapFactorizationData (W₁ := E) (W₂ := M) f.f
        have hsq : (A.a ≫ G.map d.i) ≫ G.map d.p = d.i ≫ (d.p ≫ B.a) := by
          rw [Category.assoc, ← G.map_comp, d.fac, f.h, ← Category.assoc, d.fac]
        have hULP_Gp : HasUniqueLiftingProperty d.i (G.map d.p) :=
          MorphismProperty.IsOrthogonalFactorization.hasUniqueLiftingProperty_of_mem
            (W₁ := E) (W₂ := M) d.i (G.map d.p) d.hi (hM d.hp)
        obtain ⟨γ, ⟨hγe, hγm⟩, _⟩ := (hasUniqueLiftingProperty_iff d.i (G.map d.p)).mp hULP_Gp hsq
        have hULP_p : HasUniqueLiftingProperty d.i d.p :=
          MorphismProperty.IsOrthogonalFactorization.hasUniqueLiftingProperty_of_mem
            (W₁ := E) (W₂ := M) d.i d.p d.hi d.hp
        have hcounit : γ ≫ G.ε.app d.Z = 𝟙 d.Z := by
          refine hULP_p.lift_eq_of_fac
            ⟨show d.i ≫ d.p = d.i ≫ d.p from rfl⟩ (γ ≫ G.ε.app d.Z) (𝟙 d.Z) ?_ ?_
            (Category.comp_id d.i) (Category.id_comp d.p)
          · have hnat : G.map d.i ≫ G.ε.app d.Z = G.ε.app A.A ≫ d.i := G.ε.naturality d.i
            rw [← Category.assoc, hγe, Category.assoc, hnat,
              ← Category.assoc, A.counit, Category.id_comp]
          · have hnat : G.map d.p ≫ G.ε.app B.A = G.ε.app d.Z ≫ d.p := G.ε.naturality d.p
            rw [Category.assoc, ← hnat, ← Category.assoc, hγm,
              Category.assoc, B.counit, Category.comp_id]
        have hULP_GGp : HasUniqueLiftingProperty d.i (G.map (G.map d.p)) :=
          MorphismProperty.IsOrthogonalFactorization.hasUniqueLiftingProperty_of_mem
            (W₁ := E) (W₂ := M) d.i (G.map (G.map d.p)) d.hi (hM (hM d.hp))
        have hcoassoc : γ ≫ G.δ.app d.Z = γ ≫ G.map γ := by
          have hleft₁ : d.i ≫ (γ ≫ G.δ.app d.Z) = A.a ≫ G.δ.app A.A ≫ G.map (G.map d.i) := by
            have hnat : G.map d.i ≫ G.δ.app d.Z = G.δ.app A.A ≫ G.map (G.map d.i) :=
              G.δ.naturality d.i
            rw [← Category.assoc, hγe, Category.assoc, hnat]
          have hright₁ : (γ ≫ G.δ.app d.Z) ≫ G.map (G.map d.p) = d.p ≫ B.a ≫ G.δ.app B.A := by
            have hnat : G.map d.p ≫ G.δ.app B.A = G.δ.app d.Z ≫ G.map (G.map d.p) :=
              G.δ.naturality d.p
            rw [Category.assoc, ← hnat, ← Category.assoc, hγm, Category.assoc]
          have hleft₂ : d.i ≫ (γ ≫ G.map γ) = A.a ≫ G.δ.app A.A ≫ G.map (G.map d.i) := by
            rw [← Category.assoc, hγe, Category.assoc, ← G.map_comp, hγe, G.map_comp,
              ← Category.assoc, ← A.coassoc, Category.assoc]
          have hright₂ : (γ ≫ G.map γ) ≫ G.map (G.map d.p) = d.p ≫ B.a ≫ G.δ.app B.A := by
            rw [Category.assoc, ← G.map_comp, hγm, G.map_comp, ← Category.assoc, hγm,
              Category.assoc, ← B.coassoc]
          have hsq₂ : (A.a ≫ G.δ.app A.A ≫ G.map (G.map d.i)) ≫ G.map (G.map d.p) =
              d.i ≫ (d.p ≫ B.a ≫ G.δ.app B.A) := by
            rw [← hleft₁, Category.assoc, hright₁]
          exact hULP_GGp.lift_eq_of_fac ⟨hsq₂⟩ (γ ≫ G.δ.app d.Z) (γ ≫ G.map γ)
            hleft₁ hright₁ hleft₂ hright₂
        let Zc : G.Coalgebra :=
          { A := d.Z
            a := γ
            counit := hcounit
            coassoc := hcoassoc }
        let iHom : A ⟶ Zc := { f := d.i, h := hγe.symm }
        let pHom : Zc ⟶ B := { f := d.p, h := hγm }
        exact ⟨{ Z := Zc
                 i := iHom
                 p := pHom
                 fac := Coalgebra.Hom.ext' _ _ _ _ d.fac
                 hi := d.hi
                 hp := d.hp }⟩ }
  exact MorphismProperty.IsOrthogonalFactorization.of_isomorphisms_le
    (E.inverseImage G.forget) (M.inverseImage G.forget)
    (fun _ _ f hf ↦ by
      have : IsIso f := hf
      exact MorphismProperty.IsOrthogonalFactorization.isomorphisms_le_left E M (G.forget.map f)
        inferInstance)
    (fun _ _ f hf ↦ by
      have : IsIso f := hf
      exact MorphismProperty.IsOrthogonalFactorization.isomorphisms_le_right E M (G.forget.map f)
        inferInstance)
    (fun {A B X Y} e m he hm ↦ by
      rw [hasUniqueLiftingProperty_iff]
      intro u v sq
      have he' : E e.f := he
      have hm' : M m.f := hm
      have hsq : u.f ≫ m.f = e.f ≫ v.f := congrArg Coalgebra.Hom.f sq
      have hULP : HasUniqueLiftingProperty e.f m.f :=
        MorphismProperty.IsOrthogonalFactorization.hasUniqueLiftingProperty_of_mem
          (W₁ := E) (W₂ := M) e.f m.f he' hm'
      obtain ⟨d, ⟨hed, hdm⟩, hd_uniq⟩ := (hasUniqueLiftingProperty_iff e.f m.f).mp hULP hsq
      have hULP_Gm : HasUniqueLiftingProperty e.f (G.map m.f) :=
        MorphismProperty.IsOrthogonalFactorization.hasUniqueLiftingProperty_of_mem
          (W₁ := E) (W₂ := M) e.f (G.map m.f) he' (hM hm')
      have hcoh : B.a ≫ G.map d = d ≫ X.a := by
        have hleft₁ : e.f ≫ (B.a ≫ G.map d) = A.a ≫ G.map u.f := by
          rw [← Category.assoc, ← e.h, Category.assoc, ← G.map_comp, hed]
        have hright₁ : (B.a ≫ G.map d) ≫ G.map m.f = v.f ≫ Y.a := by
          rw [Category.assoc, ← G.map_comp, hdm, v.h]
        have hleft₂ : e.f ≫ (d ≫ X.a) = A.a ≫ G.map u.f := by
          rw [← Category.assoc, hed, u.h]
        have hright₂ : (d ≫ X.a) ≫ G.map m.f = v.f ≫ Y.a := by
          rw [Category.assoc, m.h, ← Category.assoc, hdm]
        have hsq' : (A.a ≫ G.map u.f) ≫ G.map m.f = e.f ≫ (v.f ≫ Y.a) := by
          rw [← hleft₁, Category.assoc, hright₁]
        exact hULP_Gm.lift_eq_of_fac ⟨hsq'⟩ (B.a ≫ G.map d) (d ≫ X.a)
          hleft₁ hright₁ hleft₂ hright₂
      let dHom : B ⟶ X := { f := d, h := hcoh }
      refine ⟨dHom, ⟨Coalgebra.Hom.ext' _ _ _ _ hed, Coalgebra.Hom.ext' _ _ _ _ hdm⟩, ?_⟩
      intro d' ⟨hd'₁, hd'₂⟩
      exact Coalgebra.Hom.ext' _ _ _ _
        (hd_uniq d'.f ⟨congrArg Coalgebra.Hom.f hd'₁, congrArg Coalgebra.Hom.f hd'₂⟩))

/-- Lifting a proper factorisation system `(E, M)` from `C` to `G.Coalgebra` whenever `G` preserves
`M`-morphisms. -/
theorem isProperFactorization_coalgebra {G : Comonad C} {E M : MorphismProperty C}
    [IsProperFactorization E M]
    (hM : ∀ ⦃X Y : C⦄ {m : X ⟶ Y}, M m → M (G.map m)) :
    IsProperFactorization
      (E.inverseImage G.forget) (M.inverseImage G.forget) := by
  rw [isProperFactorization_iff]
  refine ⟨isOrthogonalFactorization_coalgebra hM, ?_, ?_⟩
  · intro _ _ e he
    have : Epi (G.forget.map e) :=
      IsProperFactorization.epi_of_mem_left (W₁ := E) (W₂ := M) he
    exact G.forget.epi_of_epi_map this
  · intro _ _ m hm
    have : Mono (G.forget.map m) :=
      IsProperFactorization.mono_of_mem_right (W₁ := E) (W₂ := M) hm
    exact G.forget.mono_of_mono_map this

/-- Concrete witness: lifting the `(epimorphisms, monomorphisms)` proper factorisation system on
`Type u` to the Eilenberg–Moore category of coalgebras of the identity comonad `Comonad.id`. -/
theorem isProperFactorization_id_coalgebra_type :
    IsProperFactorization
      ((MorphismProperty.epimorphisms (Type u)).inverseImage (Comonad.id (Type u)).forget)
      ((MorphismProperty.monomorphisms (Type u)).inverseImage (Comonad.id (Type u)).forget) :=
  isProperFactorization_coalgebra (G := Comonad.id (Type u)) (fun _ _ _ hm ↦ hm)

end CoalgebraLifting

section OpenPathwiseEmbeddingSpans

variable {C : Type u} [Category.{v} C]

/-- Two objects `A, B : C` are related by an open pathwise-embedding span over a comonad `G` if
there exist a `G`-coalgebra `R` and morphisms `f : R ⟶ G.cofree.obj A` and `g : R ⟶ G.cofree.obj B`
that are both pathwise embeddings and open morphisms. -/
def OpenPathwiseEmbeddingSpan (G : Comonad C) (M : MorphismProperty G.Coalgebra)
    (IsPath : G.Coalgebra → Prop) (A B : C) : Prop :=
  ∃ (R : G.Coalgebra) (f : R ⟶ G.cofree.obj A) (g : R ⟶ G.cofree.obj B),
    MorphismProperty.IsPathwiseEmbedding M IsPath f ∧
    MorphismProperty.IsOpenMorphism M IsPath f ∧
    MorphismProperty.IsPathwiseEmbedding M IsPath g ∧
    MorphismProperty.IsOpenMorphism M IsPath g

/-- Unfolding identity for `OpenPathwiseEmbeddingSpan`. -/
theorem openPathwiseEmbeddingSpan_def (G : Comonad C) (M : MorphismProperty G.Coalgebra)
    (IsPath : G.Coalgebra → Prop) (A B : C) :
    OpenPathwiseEmbeddingSpan G M IsPath A B =
      (∃ (R : G.Coalgebra) (f : R ⟶ G.cofree.obj A) (g : R ⟶ G.cofree.obj B),
        MorphismProperty.IsPathwiseEmbedding M IsPath f ∧
        MorphismProperty.IsOpenMorphism M IsPath f ∧
        MorphismProperty.IsPathwiseEmbedding M IsPath g ∧
        MorphismProperty.IsOpenMorphism M IsPath g) :=
  rfl

/-- Characterization of `OpenPathwiseEmbeddingSpan`. -/
theorem openPathwiseEmbeddingSpan_iff (G : Comonad C) (M : MorphismProperty G.Coalgebra)
    (IsPath : G.Coalgebra → Prop) {A B : C} :
    OpenPathwiseEmbeddingSpan G M IsPath A B ↔
      ∃ (R : G.Coalgebra) (f : R ⟶ G.cofree.obj A) (g : R ⟶ G.cofree.obj B),
        MorphismProperty.IsPathwiseEmbedding M IsPath f ∧
        MorphismProperty.IsOpenMorphism M IsPath f ∧
        MorphismProperty.IsPathwiseEmbedding M IsPath g ∧
        MorphismProperty.IsOpenMorphism M IsPath g :=
  Iff.rfl

/-- Open pathwise-embedding spans are reflexive. -/
@[simp]
theorem OpenPathwiseEmbeddingSpan.refl (G : Comonad C) (M : MorphismProperty G.Coalgebra)
    (IsPath : G.Coalgebra → Prop) (A : C) :
    OpenPathwiseEmbeddingSpan G M IsPath A A :=
  ⟨G.cofree.obj A, 𝟙 _, 𝟙 _,
    MorphismProperty.IsPathwiseEmbedding.id M IsPath _,
    MorphismProperty.IsOpenMorphism.id M IsPath _,
    MorphismProperty.IsPathwiseEmbedding.id M IsPath _,
    MorphismProperty.IsOpenMorphism.id M IsPath _⟩

/-- Open pathwise-embedding spans are symmetric. -/
theorem OpenPathwiseEmbeddingSpan.symm {G : Comonad C} {M : MorphismProperty G.Coalgebra}
    {IsPath : G.Coalgebra → Prop} {A B : C}
    (h : OpenPathwiseEmbeddingSpan G M IsPath A B) :
    OpenPathwiseEmbeddingSpan G M IsPath B A := by
  obtain ⟨R, f, g, hfe, hfo, hge, hgo⟩ := h
  exact ⟨R, g, f, hge, hgo, hfe, hfo⟩

end OpenPathwiseEmbeddingSpans

end Comonad

end CategoryTheory
