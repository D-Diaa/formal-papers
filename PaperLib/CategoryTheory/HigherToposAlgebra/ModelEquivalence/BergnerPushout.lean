module

public import PaperLib.AlgebraicTopology.ModelCategory.Proper.Basic
public import PaperLib.AlgebraicTopology.ModelCategory.Proper.Gluing
public import PaperLib.AlgebraicTopology.ModelCategory.Proper.Separation
public import PaperLib.CategoryTheory.HigherToposAlgebra.ModelEquivalence.BergnerFixedObj
public import PaperLib.CategoryTheory.HigherToposAlgebra.ModelEquivalence.KanColimits
public import PaperLib.CategoryTheory.HigherToposAlgebra.ModelEquivalence.QuillenCriteria

/-!
# Alternating-Word Pushout Analysis for Free Single-Arrow Attachments

Given a monomorphism `u : A ⟶ B` in `SSet.{u}` and a morphism
`f : (freeArrowCatFunctor O x y).obj A ⟶ C` in `FixedObjCat O`, this module constructs the
pushout `attachFreeArrow C u f₀` directly via degreewise reduced alternating words in `C` and
`B \ range(u)`, filters each mapping space by word length, identifies each filtration step as a
pushout along an iterated pushout-product `(A ↪ B)^{\Box (n+1)}`, and deduces:

* `mono_map_of_isPushout_freeArrow`: every mapping-space component `i'.map a b` of a pushout of
  `(freeArrowCatFunctor O x y).map u` is a monomorphism.
* `anodyneExtensions_map_of_isPushout_freeArrow`: if `u` is an anodyne extension, every mapping
  space component `i'.map a b` of a pushout of `(freeArrowCatFunctor O x y).map u` is an anodyne
  extension.
* `weakEquivalence_of_isPushout_freeArrow_gluing`: gluing invariance of Kan–Quillen weak
  equivalences along pushouts of `(freeArrowCatFunctor O x y).map u`.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite
  MorphismProperty HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

universe u

namespace CategoryTheory.EnrichedCat.FixedObjCat

/-! ### 1. Degreewise Reduced Alternating Words -/

section ReducedWords

private lemma dite_pos' {P : Prop} {inst : Decidable P} {α : Sort*} {t : P → α} {e : ¬P → α}
    (h : P) : @dite α P inst t e = t h := by
  cases inst with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

private lemma dite_neg' {P : Prop} {inst : Decidable P} {α : Sort*} {t : P → α} {e : ¬P → α}
    (h : ¬P) : @dite α P inst t e = e h := by
  cases inst with
  | isTrue ht => exact absurd ht h
  | isFalse _ => rfl

private lemma mono_app_injective {A B : SSet.{u}} (u : A ⟶ B) [Mono u]
    (k : SimplexCategoryᵒᵖ) :
    Function.Injective (u.app k) :=
  (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app u).1 inferInstance k)

/-- Reduced alternating word at simplex degree `k` from `a` to `b` in `C` and `B \ range(u)`. -/
private inductive RedWord {O : Type u} (C : FixedObjCat O) (x y : O) {A B : SSet.{u}}
    (u : A ⟶ B) (k : SimplexCategoryᵒᵖ) : O → O → Type u where
  | nil {a b : O} (c : (C.Hom a b).obj k) : RedWord C x y u k a b
  | cons {a b : O} (c : (C.Hom a x).obj k)
      (b₁ : B.obj k) (hb₁ : b₁ ∉ Set.range (u.app k))
      (rest : RedWord C x y u k y b) : RedWord C x y u k a b

namespace RedWord

variable {O : Type u} {C : FixedObjCat O} {x y : O} {A B : SSet.{u}} {u : A ⟶ B}

/-- Number of `B \ range(u)` letters in a reduced alternating word. -/
private def len {k : SimplexCategoryᵒᵖ} {a b : O} : RedWord C x y u k a b → ℕ
  | .nil _ => 0
  | .cons _ _ _ rest => rest.len + 1

/-- Left multiplication of a reduced word by a degree-`k` morphism in `C`. -/
private def lAct {k : SimplexCategoryᵒᵖ} {a a' b : O} (c₀ : (C.Hom a a').obj k) :
    RedWord C x y u k a' b → RedWord C x y u k a b
  | .nil c => .nil (degComp C k c₀ c)
  | .cons c b₁ hb₁ rest => .cons (degComp C k c₀ c) b₁ hb₁ rest

private lemma lAct_id {k : SimplexCategoryᵒᵖ} {a b : O} (w : RedWord C x y u k a b) :
    w.lAct (degId C k a) = w := by
  cases w with
  | nil c => exact congrArg RedWord.nil (degId_comp C k c)
  | cons c b₁ hb₁ rest =>
      exact congrArg (fun c' ↦ RedWord.cons c' b₁ hb₁ rest) (degId_comp C k c)

private lemma lAct_comp {k : SimplexCategoryᵒᵖ} {a a' a'' b : O}
    (c₁ : (C.Hom a a').obj k) (c₂ : (C.Hom a' a'').obj k) (w : RedWord C x y u k a'' b) :
    w.lAct (degComp C k c₁ c₂) = (w.lAct c₂).lAct c₁ := by
  cases w with
  | nil c => exact congrArg RedWord.nil (degComp_assoc C k c₁ c₂ c)
  | cons c b₁ hb₁ rest =>
      exact congrArg (fun c' ↦ RedWord.cons c' b₁ hb₁ rest) (degComp_assoc C k c₁ c₂ c)

private lemma lAct_len {k : SimplexCategoryᵒᵖ} {a a' b : O}
    (c₀ : (C.Hom a a').obj k) (w : RedWord C x y u k a' b) :
    (w.lAct c₀).len = w.len := by
  cases w <;> rfl

/-- Composition of reduced alternating words at simplex degree `k`. -/
private def comp {k : SimplexCategoryᵒᵖ} {a b c : O} :
    RedWord C x y u k a b → RedWord C x y u k b c → RedWord C x y u k a c
  | .nil c₀, w₂ => w₂.lAct c₀
  | .cons c₀ b₁ hb₁ rest, w₂ => .cons c₀ b₁ hb₁ (rest.comp w₂)

private lemma id_comp {k : SimplexCategoryᵒᵖ} {a b : O} (w : RedWord C x y u k a b) :
    (RedWord.nil (degId C k a)).comp w = w :=
  lAct_id w

private lemma comp_id {k : SimplexCategoryᵒᵖ} {a b : O} (w : RedWord C x y u k a b) :
    w.comp (.nil (degId C k b)) = w := by
  induction w with
  | nil c => exact congrArg RedWord.nil (degComp_id C k c)
  | cons c b₁ hb₁ rest ih => exact congrArg (RedWord.cons c b₁ hb₁) ih

private lemma lAct_comp_word {k : SimplexCategoryᵒᵖ} {a a' b c : O}
    (c₀ : (C.Hom a a').obj k) (w₁ : RedWord C x y u k a' b) (w₂ : RedWord C x y u k b c) :
    (w₁.lAct c₀).comp w₂ = (w₁.comp w₂).lAct c₀ := by
  cases w₁ with
  | nil c => exact lAct_comp c₀ c w₂
  | cons _ _ _ _ => rfl

private lemma comp_assoc {k : SimplexCategoryᵒᵖ} {a b c d : O}
    (w₁ : RedWord C x y u k a b) (w₂ : RedWord C x y u k b c) (w₃ : RedWord C x y u k c d) :
    (w₁.comp w₂).comp w₃ = w₁.comp (w₂.comp w₃) := by
  induction w₁ with
  | nil c₀ => exact lAct_comp_word c₀ w₂ w₃
  | cons c₀ b₁ hb₁ rest ih => exact congrArg (RedWord.cons c₀ b₁ hb₁) (ih w₂)

/-- Insert a raw letter `b₁ : B.obj k` in front of `rest`, collapsing into `C` via `f₀` whenever
`b₁ ∈ Set.range (u.app k)`. -/
private noncomputable def insertRaw (f₀ : A ⟶ C.Hom x y) {k : SimplexCategoryᵒᵖ} {a b : O}
    (c : (C.Hom a x).obj k) (b₁ : B.obj k) (rest : RedWord C x y u k y b) : RedWord C x y u k a b :=
  @dite _ (b₁ ∈ Set.range (u.app k)) (Classical.propDecidable _)
    (fun h ↦ rest.lAct (degComp C k c (f₀.app k h.choose)))
    (fun h ↦ .cons c b₁ h rest)

private lemma insertRaw_of_mem (f₀ : A ⟶ C.Hom x y) [Mono u] {k : SimplexCategoryᵒᵖ} {a b : O}
    (c : (C.Hom a x).obj k) (a₁ : A.obj k) (rest : RedWord C x y u k y b) :
    insertRaw f₀ c (u.app k a₁) rest = rest.lAct (degComp C k c (f₀.app k a₁)) := by
  have hmem : u.app k a₁ ∈ Set.range (u.app k) := ⟨a₁, rfl⟩
  simp only [insertRaw, dite_pos' hmem]
  have hch : hmem.choose = a₁ := mono_app_injective u k hmem.choose_spec
  rw [hch]

private lemma insertRaw_of_not_mem (f₀ : A ⟶ C.Hom x y) {k : SimplexCategoryᵒᵖ} {a b : O}
    (c : (C.Hom a x).obj k) (b₁ : B.obj k) (hb₁ : b₁ ∉ Set.range (u.app k))
    (rest : RedWord C x y u k y b) :
    insertRaw f₀ c b₁ rest = .cons c b₁ hb₁ rest := by
  simp only [insertRaw, dite_neg' hb₁]

private lemma insertRaw_len_of_mem (f₀ : A ⟶ C.Hom x y) {k : SimplexCategoryᵒᵖ} {a b : O}
    (c : (C.Hom a x).obj k) (b₁ : B.obj k) (hb₁ : b₁ ∈ Set.range (u.app k))
    (rest : RedWord C x y u k y b) :
    (insertRaw f₀ c b₁ rest).len = rest.len := by
  simp only [insertRaw, dite_pos' hb₁, lAct_len]

private lemma insertRaw_len_le (f₀ : A ⟶ C.Hom x y) {k : SimplexCategoryᵒᵖ} {a b : O}
    (c : (C.Hom a x).obj k) (b₁ : B.obj k) (rest : RedWord C x y u k y b) :
    (insertRaw f₀ c b₁ rest).len ≤ rest.len + 1 := by
  by_cases h : b₁ ∈ Set.range (u.app k)
  · rw [insertRaw_len_of_mem f₀ c b₁ h rest]; exact Nat.le_succ _
  · rw [insertRaw_of_not_mem f₀ c b₁ h rest]; exact le_rfl

private lemma lAct_insertRaw (f₀ : A ⟶ C.Hom x y) {k : SimplexCategoryᵒᵖ} {a a' b : O}
    (c₀ : (C.Hom a a').obj k) (c : (C.Hom a' x).obj k) (b₁ : B.obj k)
    (rest : RedWord C x y u k y b) :
    (insertRaw f₀ c b₁ rest).lAct c₀ = insertRaw f₀ (degComp C k c₀ c) b₁ rest := by
  by_cases h : b₁ ∈ Set.range (u.app k)
  · simp only [insertRaw, dite_pos' h, ← lAct_comp, degComp_assoc]
  · simp only [insertRaw, dite_neg' h, lAct]

private lemma insertRaw_comp (f₀ : A ⟶ C.Hom x y) {k : SimplexCategoryᵒᵖ} {a b d : O}
    (c : (C.Hom a x).obj k) (b₁ : B.obj k)
    (rest : RedWord C x y u k y b) (w₂ : RedWord C x y u k b d) :
    (insertRaw f₀ c b₁ rest).comp w₂ = insertRaw f₀ c b₁ (rest.comp w₂) := by
  by_cases h : b₁ ∈ Set.range (u.app k)
  · simp only [insertRaw, dite_pos' h, lAct_comp_word]
  · simp only [insertRaw, dite_neg' h, comp]

/-- Simplicial transition map on reduced alternating words along `θ : k₁ ⟶ k₂`. -/
private noncomputable def smap (f₀ : A ⟶ C.Hom x y) {k₁ k₂ : SimplexCategoryᵒᵖ} (θ : k₁ ⟶ k₂)
    {a b : O} : RedWord C x y u k₁ a b → RedWord C x y u k₂ a b
  | .nil c => .nil ((C.Hom a b).map θ c)
  | .cons c b₁ _ rest => insertRaw f₀ ((C.Hom a x).map θ c) (B.map θ b₁) (rest.smap f₀ θ)

private lemma smap_lAct (f₀ : A ⟶ C.Hom x y) {k₁ k₂ : SimplexCategoryᵒᵖ}
    (θ : k₁ ⟶ k₂) {a a' b : O} (c₀ : (C.Hom a a').obj k₁) (w : RedWord C x y u k₁ a' b) :
    (w.lAct c₀).smap f₀ θ = (w.smap f₀ θ).lAct ((C.Hom a a').map θ c₀) := by
  cases w with
  | nil c => exact congrArg RedWord.nil (degMap_comp C θ c₀ c)
  | cons c b₁ hb₁ rest =>
      change insertRaw f₀ ((C.Hom a x).map θ (degComp C k₁ c₀ c)) (B.map θ b₁)
          (rest.smap f₀ θ) =
        (insertRaw f₀ ((C.Hom a' x).map θ c) (B.map θ b₁) (rest.smap f₀ θ)).lAct
          ((C.Hom a a').map θ c₀)
      rw [degMap_comp, ← lAct_insertRaw]

private lemma smap_insertRaw (f₀ : A ⟶ C.Hom x y) [Mono u] {k₁ k₂ : SimplexCategoryᵒᵖ}
    (θ : k₁ ⟶ k₂) {a b : O} (c : (C.Hom a x).obj k₁) (b₁ : B.obj k₁)
    (rest : RedWord C x y u k₁ y b) :
    (insertRaw f₀ c b₁ rest).smap f₀ θ =
      insertRaw f₀ ((C.Hom a x).map θ c) (B.map θ b₁) (rest.smap f₀ θ) := by
  by_cases h : b₁ ∈ Set.range (u.app k₁)
  · rcases h with ⟨a₁, rfl⟩
    rw [insertRaw_of_mem f₀ c a₁ rest, smap_lAct, degMap_comp]
    have hnat_u : B.map θ (u.app k₁ a₁) = u.app k₂ (A.map θ a₁) :=
      (NatTrans.naturality_apply u θ a₁).symm
    have hnat_f : (C.Hom x y).map θ (f₀.app k₁ a₁) = f₀.app k₂ (A.map θ a₁) :=
      (NatTrans.naturality_apply f₀ θ a₁).symm
    rw [hnat_u, hnat_f, insertRaw_of_mem]
  · rw [insertRaw_of_not_mem f₀ c b₁ h rest, smap]

private lemma smap_id (f₀ : A ⟶ C.Hom x y) (k : SimplexCategoryᵒᵖ) {a b : O}
    (w : RedWord C x y u k a b) :
    w.smap f₀ (𝟙 k) = w := by
  induction w with
  | nil c =>
      have hc : (C.Hom _ _).map (𝟙 k) c = c := by rw [Functor.map_id]; rfl
      exact congrArg RedWord.nil hc
  | cons c b₁ hb₁ rest ih =>
      have hc : (C.Hom _ _).map (𝟙 k) c = c := by rw [Functor.map_id]; rfl
      have hb : B.map (𝟙 k) b₁ = b₁ := by rw [Functor.map_id]; rfl
      rw [smap, hc, hb, ih, insertRaw_of_not_mem f₀ c b₁ hb₁ rest]

private lemma smap_comp (f₀ : A ⟶ C.Hom x y) [Mono u] {k₁ k₂ k₃ : SimplexCategoryᵒᵖ}
    (θ₁ : k₁ ⟶ k₂) (θ₂ : k₂ ⟶ k₃) {a b : O} (w : RedWord C x y u k₁ a b) :
    w.smap f₀ (θ₁ ≫ θ₂) = (w.smap f₀ θ₁).smap f₀ θ₂ := by
  induction w with
  | nil c =>
      have hc : (C.Hom _ _).map (θ₁ ≫ θ₂) c =
          (C.Hom _ _).map θ₂ ((C.Hom _ _).map θ₁ c) := by
        rw [Functor.map_comp]; rfl
      exact congrArg RedWord.nil hc
  | cons c b₁ hb₁ rest ih =>
      have hc : (C.Hom _ _).map (θ₁ ≫ θ₂) c =
          (C.Hom _ _).map θ₂ ((C.Hom _ _).map θ₁ c) := by
        rw [Functor.map_comp]; rfl
      have hb : B.map (θ₁ ≫ θ₂) b₁ = B.map θ₂ (B.map θ₁ b₁) := by
        rw [Functor.map_comp]; rfl
      rw [smap, smap, smap_insertRaw, hc, hb, ih]

private lemma smap_degId (f₀ : A ⟶ C.Hom x y) {k₁ k₂ : SimplexCategoryᵒᵖ}
    (θ : k₁ ⟶ k₂) (a : O) :
    (RedWord.nil (x := x) (y := y) (u := u) (degId C k₁ a)).smap f₀ θ =
      RedWord.nil (degId C k₂ a) :=
  congrArg RedWord.nil (degMap_id C θ a)

private lemma smap_word_comp (f₀ : A ⟶ C.Hom x y) {k₁ k₂ : SimplexCategoryᵒᵖ}
    (θ : k₁ ⟶ k₂) {a b d : O}
    (w₁ : RedWord C x y u k₁ a b) (w₂ : RedWord C x y u k₁ b d) :
    (w₁.comp w₂).smap f₀ θ = (w₁.smap f₀ θ).comp (w₂.smap f₀ θ) := by
  induction w₁ with
  | nil c => exact smap_lAct f₀ θ c w₂
  | cons c b₁ hb₁ rest ih =>
      rw [comp, smap, smap, insertRaw_comp, ih]

private lemma smap_len_le (f₀ : A ⟶ C.Hom x y) {k₁ k₂ : SimplexCategoryᵒᵖ}
    (θ : k₁ ⟶ k₂) {a b : O} (w : RedWord C x y u k₁ a b) :
    (w.smap f₀ θ).len ≤ w.len := by
  induction w with
  | nil _ => exact le_rfl
  | cons c b₁ hb₁ rest ih =>
      exact (insertRaw_len_le f₀ _ _ _).trans (Nat.succ_le_succ ih)

end RedWord

end ReducedWords

/-! ### 2. Explicit Pushout Object `attachFreeArrow` -/

section AttachFreeArrow

variable {O : Type u} {x y : O} {A B : SSet.{u}}

/-- Explicit pushout of `freeArrowCat O x y u` along `f : freeArrowCat O x y A ⟶ C`, built from
degreewise reduced alternating words. -/
private noncomputable def attachFreeArrow (C : FixedObjCat O) (u : A ⟶ B) [Mono u]
    (f₀ : A ⟶ C.Hom x y) : FixedObjCat O :=
  ofDegCat
    (fun k a b ↦ RedWord C x y u k a b)
    (fun k a ↦ .nil (degId C k a))
    (fun _ _ _ _ w₁ w₂ ↦ w₁.comp w₂)
    (fun _ _ _ w ↦ RedWord.id_comp w)
    (fun _ _ _ w ↦ RedWord.comp_id w)
    (fun _ _ _ _ _ w₁ w₂ w₃ ↦ RedWord.comp_assoc w₁ w₂ w₃)
    (fun {_ _} θ _ _ w ↦ w.smap f₀ θ)
    (fun k _ _ w ↦ RedWord.smap_id f₀ k w)
    (fun {_ _ _} θ₁ θ₂ _ _ w ↦ RedWord.smap_comp f₀ θ₁ θ₂ w)
    (fun {_ _} θ a ↦ RedWord.smap_degId f₀ θ a)
    (fun {_ _} θ _ _ _ w₁ w₂ ↦ RedWord.smap_word_comp f₀ θ w₁ w₂)

/-- Canonical inclusion `C ⟶ attachFreeArrow C u f₀` sending `c` to the length-0 word `.nil c`. -/
private noncomputable def attachInl (C : FixedObjCat O) (u : A ⟶ B) [Mono u]
    (f₀ : A ⟶ C.Hom x y) : C ⟶ attachFreeArrow C u f₀ where
  map a b :=
    { app k := ↾fun c ↦ RedWord.nil c
      naturality _ _ _ := by ext _; rfl }
  map_id _ := by ext _ _; rfl
  map_comp _ _ _ := by ext _ _; rfl

/-- Generator map `B ⟶ (attachFreeArrow C u f₀).Hom x y` inserting a single `B`-letter. -/
private noncomputable def attachInrGen (C : FixedObjCat O) (u : A ⟶ B) [Mono u]
    (f₀ : A ⟶ C.Hom x y) : B ⟶ (attachFreeArrow C u f₀).Hom x y where
  app k := ↾fun b₁ ↦ RedWord.insertRaw f₀ (degId C k x) b₁ (.nil (degId C k y))
  naturality _ _ θ := by
    ext b₁
    change RedWord.insertRaw f₀ (degId C _ x) (B.map θ b₁) (.nil (degId C _ y)) =
      (RedWord.insertRaw f₀ (degId C _ x) b₁ (.nil (degId C _ y))).smap f₀ θ
    rw [RedWord.smap_insertRaw, degMap_id, RedWord.smap_degId]

/-- Canonical map `freeArrowCat O x y B ⟶ attachFreeArrow C u f₀`. -/
private noncomputable def attachInr (C : FixedObjCat O) (u : A ⟶ B) [Mono u]
    (f₀ : A ⟶ C.Hom x y) : (freeArrowCatFunctor O x y).obj B ⟶ attachFreeArrow C u f₀ :=
  ((freeArrowAdj O x y).homEquiv B (attachFreeArrow C u f₀)).symm (attachInrGen C u f₀)

private lemma attach_sq_comm (C : FixedObjCat O) (u : A ⟶ B) [Mono u]
    (f : (freeArrowCatFunctor O x y).obj A ⟶ C) :
    (freeArrowCatFunctor O x y).map u ≫
        attachInr C u ((freeArrowAdj O x y).homEquiv A C f) =
      f ≫ attachInl C u ((freeArrowAdj O x y).homEquiv A C f) := by
  let f₀ := (freeArrowAdj O x y).homEquiv A C f
  apply ((freeArrowAdj O x y).homEquiv A (attachFreeArrow C u f₀)).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  dsimp only [attachInr]
  rw [Equiv.apply_symm_apply]
  ext k a₁
  change RedWord.insertRaw f₀ (degId C k x) (u.app k a₁) (.nil (degId C k y)) =
    .nil (f₀.app k a₁)
  rw [RedWord.insertRaw_of_mem]
  change RedWord.nil (degComp C k (degComp C k (degId C k x) (f₀.app k a₁)) (degId C k y)) =
    .nil (f₀.app k a₁)
  rw [degId_comp, degComp_id]

/-- Evaluate a reduced word in a target category `E` given a cocone `(p₁₀, p₂)`. -/
private def descWord {C E : FixedObjCat O} {u : A ⟶ B}
    (p₁₀ : B ⟶ E.Hom x y) (p₂ : C ⟶ E) {k : SimplexCategoryᵒᵖ} {a b : O} :
    RedWord C x y u k a b → (E.Hom a b).obj k
  | .nil c => (p₂.map a b).app k c
  | .cons c b₁ _ rest =>
      degComp E k ((p₂.map a x).app k c) (degComp E k (p₁₀.app k b₁) (descWord p₁₀ p₂ rest))

private lemma descWord_lAct {C E : FixedObjCat O} {u : A ⟶ B}
    (p₁₀ : B ⟶ E.Hom x y) (p₂ : C ⟶ E) {k : SimplexCategoryᵒᵖ} {a a' b : O}
    (c₀ : (C.Hom a a').obj k) (w : RedWord C x y u k a' b) :
    descWord p₁₀ p₂ (w.lAct c₀) = degComp E k ((p₂.map a a').app k c₀) (descWord p₁₀ p₂ w) := by
  cases w with
  | nil c => exact hom_degComp p₂ k c₀ c
  | cons c b₁ hb₁ rest =>
      dsimp only [RedWord.lAct, descWord]
      rw [hom_degComp p₂ k c₀ c, degComp_assoc]

private lemma descWord_insertRaw {C E : FixedObjCat O} {u : A ⟶ B} [Mono u]
    {f₀ : A ⟶ C.Hom x y} (p₁₀ : B ⟶ E.Hom x y) (p₂ : C ⟶ E)
    (hw : u ≫ p₁₀ = f₀ ≫ p₂.map x y) {k : SimplexCategoryᵒᵖ} {a b : O}
    (c : (C.Hom a x).obj k) (b₁ : B.obj k) (rest : RedWord C x y u k y b) :
    descWord p₁₀ p₂ (RedWord.insertRaw f₀ c b₁ rest) =
      degComp E k ((p₂.map a x).app k c) (degComp E k (p₁₀.app k b₁) (descWord p₁₀ p₂ rest)) := by
  by_cases h : b₁ ∈ Set.range (u.app k)
  · rcases h with ⟨a₁, rfl⟩
    rw [RedWord.insertRaw_of_mem, descWord_lAct, hom_degComp p₂ k, degComp_assoc]
    have hwa : p₁₀.app k (u.app k a₁) = (p₂.map x y).app k (f₀.app k a₁) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hw k) a₁
    rw [hwa]
  · rw [RedWord.insertRaw_of_not_mem f₀ c b₁ h rest, descWord]

private lemma descWord_smap {C E : FixedObjCat O} {u : A ⟶ B} [Mono u]
    {f₀ : A ⟶ C.Hom x y} (p₁₀ : B ⟶ E.Hom x y) (p₂ : C ⟶ E)
    (hw : u ≫ p₁₀ = f₀ ≫ p₂.map x y) {k₁ k₂ : SimplexCategoryᵒᵖ} (θ : k₁ ⟶ k₂)
    {a b : O} (w : RedWord C x y u k₁ a b) :
    descWord p₁₀ p₂ (w.smap f₀ θ) = (E.Hom a b).map θ (descWord p₁₀ p₂ w) := by
  induction w with
  | nil c => exact NatTrans.naturality_apply (p₂.map _ _) θ c
  | cons c b₁ hb₁ rest ih =>
      rw [RedWord.smap, descWord_insertRaw p₁₀ p₂ hw, ih, descWord, degMap_comp, degMap_comp]
      rw [NatTrans.naturality_apply (p₂.map _ _) θ c, NatTrans.naturality_apply p₁₀ θ b₁]

private lemma descWord_comp {C E : FixedObjCat O} {u : A ⟶ B}
    (p₁₀ : B ⟶ E.Hom x y) (p₂ : C ⟶ E) {k : SimplexCategoryᵒᵖ} {a b d : O}
    (w₁ : RedWord C x y u k a b) (w₂ : RedWord C x y u k b d) :
    descWord p₁₀ p₂ (w₁.comp w₂) =
      degComp E k (descWord p₁₀ p₂ w₁) (descWord p₁₀ p₂ w₂) := by
  induction w₁ with
  | nil c => exact descWord_lAct p₁₀ p₂ c w₂
  | cons c b₁ hb₁ rest ih =>
      rw [RedWord.comp, descWord, ih, descWord, degComp_assoc, degComp_assoc]

private lemma cons_eq_comp_attachInrGen {C : FixedObjCat O} {u : A ⟶ B} [Mono u]
    (f₀ : A ⟶ C.Hom x y) {k : SimplexCategoryᵒᵖ} {a b : O}
    (c : (C.Hom a x).obj k) (b₁ : B.obj k) (hb₁ : b₁ ∉ Set.range (u.app k))
    (rest : RedWord C x y u k y b) :
    RedWord.cons c b₁ hb₁ rest =
      (RedWord.nil c).comp (((attachInrGen C u f₀).app k b₁).comp rest) := by
  change RedWord.cons c b₁ hb₁ rest =
    (RedWord.nil c).comp
      ((RedWord.insertRaw f₀ (degId C k x) b₁ (.nil (degId C k y))).comp rest)
  rw [RedWord.insertRaw_of_not_mem f₀ _ b₁ hb₁ _, RedWord.comp, RedWord.comp, RedWord.id_comp]
  change RedWord.cons c b₁ hb₁ rest = RedWord.cons (degComp C k c (degId C k x)) b₁ hb₁ rest
  rw [degComp_id]

/-- `attachFreeArrow C u f₀` is the pushout of `(freeArrowCatFunctor O x y).map u` along `f`. -/
private theorem isPushout_attachFreeArrow (C : FixedObjCat O) (u : A ⟶ B) [Mono u]
    (f : (freeArrowCatFunctor O x y).obj A ⟶ C) :
    IsPushout ((freeArrowCatFunctor O x y).map u) f
      (attachInr C u ((freeArrowAdj O x y).homEquiv A C f))
      (attachInl C u ((freeArrowAdj O x y).homEquiv A C f)) := by
  let f₀ := (freeArrowAdj O x y).homEquiv A C f
  refine IsPushout.of_isColimit
    (PushoutCocone.IsColimit.mk (attach_sq_comm C u f)
      (fun s ↦
        let p₁₀ := (freeArrowAdj O x y).homEquiv B s.pt s.inl
        have hw₀ : u ≫ p₁₀ = f₀ ≫ s.inr.map x y := by
          dsimp only [p₁₀, f₀]
          rw [← Adjunction.homEquiv_naturality_left,
            ← Adjunction.homEquiv_naturality_right]
          exact congrArg ((freeArrowAdj O x y).homEquiv A s.pt) s.condition
        { map a b :=
            { app k := ↾fun w ↦ descWord p₁₀ s.inr w
              naturality _ _ θ := by ext w; exact descWord_smap p₁₀ s.inr hw₀ θ w }
          map_id a := by ext k _; exact hom_degId s.inr k a
          map_comp a b d := by ext k p; exact descWord_comp p₁₀ s.inr p.1 p.2 })
      (fun s ↦ by
        let p₁₀ := (freeArrowAdj O x y).homEquiv B s.pt s.inl
        have hw₀ : u ≫ p₁₀ = f₀ ≫ s.inr.map x y := by
          dsimp only [p₁₀, f₀]
          rw [← Adjunction.homEquiv_naturality_left,
            ← Adjunction.homEquiv_naturality_right]
          exact congrArg ((freeArrowAdj O x y).homEquiv A s.pt) s.condition
        apply ((freeArrowAdj O x y).homEquiv B s.pt).injective
        rw [Adjunction.homEquiv_naturality_right]
        dsimp only [attachInr]
        rw [Equiv.apply_symm_apply]
        ext k b₁
        change descWord p₁₀ s.inr
          (RedWord.insertRaw f₀ (degId C k x) b₁ (.nil (degId C k y))) = p₁₀.app k b₁
        rw [descWord_insertRaw p₁₀ s.inr hw₀, descWord, hom_degId, hom_degId,
          degComp_id, degId_comp])
      (fun s ↦ hom_ext fun a b ↦ by ext k c; rfl)
      (fun s m hm₁ hm₂ ↦ hom_ext fun a b ↦ by
        ext k w
        let p₁₀ := (freeArrowAdj O x y).homEquiv B s.pt s.inl
        have hm₁₀ : attachInrGen C u f₀ ≫ m.map x y = p₁₀ := by
          have h := congrArg ((freeArrowAdj O x y).homEquiv B s.pt) hm₁
          dsimp only [attachInr] at h
          rwa [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply] at h
        induction w with
        | nil c =>
            exact ConcreteCategory.congr_hom
              (NatTrans.congr_app (congrArg (fun φ : C ⟶ s.pt ↦ φ.map _ _) hm₂) k) c
        | cons c b₁ hb₁ rest ih =>
            let wc : ((attachFreeArrow C u f₀).Hom _ x).obj k := RedWord.nil c
            let wb : ((attachFreeArrow C u f₀).Hom x y).obj k := (attachInrGen C u f₀).app k b₁
            let wrest : ((attachFreeArrow C u f₀).Hom y _).obj k := rest
            have hdecomp : (RedWord.cons c b₁ hb₁ rest :
                ((attachFreeArrow C u f₀).Hom _ _).obj k) =
                degComp (attachFreeArrow C u f₀) k wc
                  (degComp (attachFreeArrow C u f₀) k wb wrest) :=
              cons_eq_comp_attachInrGen f₀ c b₁ hb₁ rest
            have hm1 : (m.map _ _).app k (RedWord.cons c b₁ hb₁ rest) =
                degComp s.pt k ((m.map _ x).app k wc)
                  (degComp s.pt k ((m.map x y).app k wb) ((m.map y _).app k wrest)) :=
              (congrArg ((m.map _ _).app k) hdecomp).trans
                ((hom_degComp m k wc (degComp (attachFreeArrow C u f₀) k wb wrest)).trans
                  (congrArg (degComp s.pt k _) (hom_degComp m k wb wrest)))
            have hc : (m.map _ x).app k wc = (s.inr.map _ x).app k c :=
              ConcreteCategory.congr_hom
                (NatTrans.congr_app (congrArg (fun φ : C ⟶ s.pt ↦ φ.map _ x) hm₂) k) c
            have hb : (m.map x y).app k wb = p₁₀.app k b₁ :=
              ConcreteCategory.congr_hom (NatTrans.congr_app hm₁₀ k) b₁
            have hr : (m.map y _).app k wrest = descWord p₁₀ s.inr rest := ih
            exact hm1.trans (by rw [hc, hb, hr]; rfl)))

end AttachFreeArrow

/-! ### 3. Word-Length Filtration and Iterated Pushout-Product -/

section Filtration

variable {O : Type u} {x y : O} {A B : SSet.{u}}

/-- Filtration subcomplex of `(attachFreeArrow C u f₀).Hom a b` by word length `≤ n`. -/
private noncomputable def filtSub (C : FixedObjCat O) (u : A ⟶ B) [Mono u]
    (f₀ : A ⟶ C.Hom x y) (a b : O) (n : ℕ) :
    ((attachFreeArrow C u f₀).Hom a b).Subcomplex where
  obj k := Set.ofPred fun w : RedWord C x y u k a b ↦ w.len ≤ n
  map {_ _} θ _ hw := (RedWord.smap_len_le f₀ θ _).trans hw

private lemma mem_filtSub_iff {C : FixedObjCat O} {u : A ⟶ B} [Mono u]
    {f₀ : A ⟶ C.Hom x y} {a b : O} {n : ℕ} {k : SimplexCategoryᵒᵖ}
    {w : RedWord C x y u k a b} :
    w ∈ (filtSub C u f₀ a b n).obj k ↔ w.len ≤ n := Iff.rfl

private lemma filtSub_mono (C : FixedObjCat O) (u : A ⟶ B) [Mono u]
    (f₀ : A ⟶ C.Hom x y) (a b : O) {n m : ℕ} (h : n ≤ m) :
    filtSub C u f₀ a b n ≤ filtSub C u f₀ a b m :=
  fun _ _ hw ↦ mem_filtSub_iff.2 ((mem_filtSub_iff.1 hw).trans h)

private lemma filtSub_covers (C : FixedObjCat O) (u : A ⟶ B) [Mono u]
    (f₀ : A ⟶ C.Hom x y) (a b : O) (k : SimplexCategoryᵒᵖ) (w : RedWord C x y u k a b) :
    ∃ n : ℕ, w ∈ (filtSub C u f₀ a b n).obj k :=
  ⟨w.len, mem_filtSub_iff.2 le_rfl⟩

/-- The `0`-th filtration stage `(filtSub C u f₀ a b 0).toSSet` is isomorphic to `C.Hom a b`. -/
private noncomputable def filtSubZeroIso (C : FixedObjCat O) (u : A ⟶ B) [Mono u]
    (f₀ : A ⟶ C.Hom x y) (a b : O) :
    C.Hom a b ≅ ((filtSub C u f₀ a b 0) : SSet.{u}) where
  hom :=
    { app k := ↾fun c ↦ ⟨RedWord.nil c, mem_filtSub_iff.2 le_rfl⟩
      naturality _ _ _ := by ext _; rfl }
  inv :=
    { app k := ↾fun p ↦
        match p with
        | ⟨.nil c, _⟩ => c
        | ⟨.cons _ _ _ rest, h⟩ => absurd (mem_filtSub_iff.1 h) (Nat.not_succ_le_zero rest.len)
      naturality _ _ _ := by
        ext ⟨w, hw⟩
        cases w with
        | nil _ => rfl
        | cons _ _ _ rest => exact absurd (mem_filtSub_iff.1 hw) (Nat.not_succ_le_zero rest.len) }
  hom_inv_id := by ext _ _; rfl
  inv_hom_id := by
    ext k ⟨w, hw⟩
    cases w with
    | nil _ => rfl
    | cons _ _ _ rest => exact absurd (mem_filtSub_iff.1 hw) (Nat.not_succ_le_zero rest.len)

private lemma filtSubZeroIso_hom_comp_ι (C : FixedObjCat O) (u : A ⟶ B) [Mono u]
    (f₀ : A ⟶ C.Hom x y) (a b : O) :
    (filtSubZeroIso C u f₀ a b).hom ≫ (filtSub C u f₀ a b 0).ι =
      (attachInl C u f₀).map a b := by
  ext _ _; rfl

/-- Right-nested `(n + 1)`-fold Cartesian power `B^{⊗ (n + 1)}`. -/
private def powObj (B : SSet.{u}) : ℕ → SSet.{u}
  | 0 => B
  | n + 1 => B ⊗ powObj B n

/-- Iterated pushout-product subcomplex of `powObj B n` where at least one factor lies in
`range(u)`. -/
private def powSub (u : A ⟶ B) : ∀ n : ℕ, (powObj B n).Subcomplex
  | 0 => SSet.Subcomplex.range u
  | n + 1 => (SSet.Subcomplex.range u).unionProd (powSub u n)

private lemma anodyneExtensions_powSub_ι (u : A ⟶ B) (hu : SSet.anodyneExtensions u) :
    ∀ n : ℕ, SSet.anodyneExtensions (powSub u n).ι
  | 0 => by
      have hmono : Mono u := SSet.anodyneExtensions_le_monomorphisms u hu
      have hm : Mono (SSet.Subcomplex.toRange u) := mono_of_mono_fac (SSet.Subcomplex.toRange_ι u)
      have hiso : IsIso (SSet.Subcomplex.toRange u) := isIso_of_mono_of_epi _
      have hArr : Arrow.mk u ≅ Arrow.mk (powSub u 0).ι :=
        Arrow.isoMk (@asIso _ _ _ _ (SSet.Subcomplex.toRange u) hiso) (Iso.refl B) (by
          change u ≫ 𝟙 B = SSet.Subcomplex.toRange u ≫ (SSet.Subcomplex.range u).ι
          rw [Category.comp_id, SSet.Subcomplex.toRange_ι])
      exact (SSet.anodyneExtensions.arrow_mk_iso_iff hArr).1 hu
  | n + 1 =>
      SSet.anodyneExtensions_unionProd_ι (SSet.Subcomplex.range u) (powSub u n)
        (anodyneExtensions_powSub_ι u hu n)

/-- Right-nested product of `C`-hom spaces `C(a, x) ⊗ C(y, x)^{⊗ n} ⊗ C(y, b)` indexing
`C`-coefficients of length-`(n + 1)` alternating words. -/
private def wordCoeffs (C : FixedObjCat O) (x y a b : O) : ℕ → SSet.{u}
  | 0 => C.Hom a x ⊗ C.Hom y b
  | n + 1 => C.Hom a x ⊗ wordCoeffs C x y y b n

/-- Evaluate a coefficient tuple and a `B`-tuple into a reduced alternating word. -/
private noncomputable def evalTuple (C : FixedObjCat O) (u : A ⟶ B) [Mono u]
    (f₀ : A ⟶ C.Hom x y) :
    ∀ (n : ℕ) (a b : O) (k : SimplexCategoryᵒᵖ),
      (wordCoeffs C x y a b n).obj k → (powObj B n).obj k → RedWord C x y u k a b
  | 0, _, _, _, cs, b₁ => RedWord.insertRaw f₀ cs.1 b₁ (.nil cs.2)
  | n + 1, _, b, k, cs, bs =>
      RedWord.insertRaw f₀ cs.1 bs.1 (evalTuple C u f₀ n y b k cs.2 bs.2)

private lemma evalTuple_smap (C : FixedObjCat O) (u : A ⟶ B) [Mono u]
    (f₀ : A ⟶ C.Hom x y) :
    ∀ (n : ℕ) (a b : O) {k₁ k₂ : SimplexCategoryᵒᵖ} (θ : k₁ ⟶ k₂)
      (cs : (wordCoeffs C x y a b n).obj k₁) (bs : (powObj B n).obj k₁),
      (evalTuple C u f₀ n a b k₁ cs bs).smap f₀ θ =
        evalTuple C u f₀ n a b k₂ ((wordCoeffs C x y a b n).map θ cs) ((powObj B n).map θ bs)
  | 0, _, _, _, _, θ, cs, b₁ => by
      dsimp only [evalTuple, wordCoeffs, powObj] at cs b₁ ⊢
      exact RedWord.smap_insertRaw (u := u) f₀ θ cs.1 b₁ (.nil cs.2)
  | n + 1, _, b, _, _, θ, cs, bs => by
      dsimp only [evalTuple, wordCoeffs, powObj] at cs bs ⊢
      rw [RedWord.smap_insertRaw (u := u), evalTuple_smap C u f₀ n y b θ cs.2 bs.2]
      rfl

private lemma evalTuple_len_le (C : FixedObjCat O) (u : A ⟶ B) [Mono u]
    (f₀ : A ⟶ C.Hom x y) :
    ∀ (n : ℕ) (a b : O) (k : SimplexCategoryᵒᵖ)
      (cs : (wordCoeffs C x y a b n).obj k) (bs : (powObj B n).obj k),
      (evalTuple C u f₀ n a b k cs bs).len ≤ n + 1
  | 0, _, _, _, cs, b₁ => RedWord.insertRaw_len_le f₀ cs.1 b₁ (.nil cs.2)
  | n + 1, _, b, k, cs, bs =>
      (RedWord.insertRaw_len_le f₀ cs.1 bs.1 _).trans
        (Nat.succ_le_succ (evalTuple_len_le C u f₀ n y b k cs.2 bs.2))

private lemma evalTuple_len_le_of_mem_powSub (C : FixedObjCat O) (u : A ⟶ B) [Mono u]
    (f₀ : A ⟶ C.Hom x y) :
    ∀ (n : ℕ) (a b : O) (k : SimplexCategoryᵒᵖ)
      (cs : (wordCoeffs C x y a b n).obj k) (bs : (powObj B n).obj k),
      bs ∈ (powSub u n).obj k → (evalTuple C u f₀ n a b k cs bs).len ≤ n
  | 0, _, _, _, cs, b₁, hb₁ => by
      dsimp only [evalTuple, wordCoeffs, powObj, powSub] at cs b₁ hb₁ ⊢
      rw [RedWord.insertRaw_len_of_mem f₀ cs.1 b₁ hb₁ (.nil cs.2)]
      exact le_rfl
  | n + 1, _, b, k, cs, bs, hbs => by
      dsimp only [evalTuple, wordCoeffs, powObj, powSub] at cs bs hbs ⊢
      rcases (SSet.Subcomplex.mem_unionProd_iff (SSet.Subcomplex.range u) (powSub u n) bs).1 hbs
        with htail | hhead
      · exact (RedWord.insertRaw_len_le f₀ cs.1 bs.1 _).trans
          (Nat.succ_le_succ (evalTuple_len_le_of_mem_powSub C u f₀ n y b k cs.2 bs.2 htail))
      · rw [RedWord.insertRaw_len_of_mem f₀ cs.1 bs.1 hhead]
        exact evalTuple_len_le C u f₀ n y b k cs.2 bs.2

private lemma evalTuple_len_eq_of_not_mem_powSub (C : FixedObjCat O) (u : A ⟶ B) [Mono u]
    (f₀ : A ⟶ C.Hom x y) :
    ∀ (n : ℕ) (a b : O) (k : SimplexCategoryᵒᵖ)
      (cs : (wordCoeffs C x y a b n).obj k) (bs : (powObj B n).obj k),
      bs ∉ (powSub u n).obj k → (evalTuple C u f₀ n a b k cs bs).len = n + 1
  | 0, _, _, _, cs, b₁, hb₁ => by
      dsimp only [evalTuple, wordCoeffs, powObj, powSub] at cs b₁ hb₁ ⊢
      rw [RedWord.insertRaw_of_not_mem f₀ cs.1 b₁ hb₁ (.nil cs.2)]
      rfl
  | n + 1, _, b, k, cs, bs, hbs => by
      dsimp only [evalTuple, wordCoeffs, powObj, powSub] at cs bs hbs ⊢
      have hiff := SSet.Subcomplex.mem_unionProd_iff (SSet.Subcomplex.range u) (powSub u n) bs
      have hhead : bs.1 ∉ Set.range (u.app k) := fun h ↦ hbs (hiff.2 (Or.inr h))
      have htail : bs.2 ∉ (powSub u n).obj k := fun h ↦ hbs (hiff.2 (Or.inl h))
      rw [RedWord.insertRaw_of_not_mem f₀ cs.1 bs.1 hhead, RedWord.len,
        evalTuple_len_eq_of_not_mem_powSub C u f₀ n y b k cs.2 bs.2 htail]

private lemma evalTuple_inj_of_not_mem_powSub (C : FixedObjCat O) (u : A ⟶ B) [Mono u]
    (f₀ : A ⟶ C.Hom x y) :
    ∀ (n : ℕ) (a b : O) (k : SimplexCategoryᵒᵖ)
      {cs cs' : (wordCoeffs C x y a b n).obj k}
      {bs bs' : (powObj B n).obj k},
      bs ∉ (powSub u n).obj k → bs' ∉ (powSub u n).obj k →
      evalTuple C u f₀ n a b k cs bs = evalTuple C u f₀ n a b k cs' bs' →
      cs = cs' ∧ bs = bs'
  | 0, _, _, _, cs, cs', b₁, b₁', hb₁, hb₁', heq => by
      dsimp only [evalTuple, wordCoeffs, powObj, powSub] at cs cs' b₁ b₁' hb₁ hb₁' heq ⊢
      rw [RedWord.insertRaw_of_not_mem f₀ cs.1 b₁ hb₁,
        RedWord.insertRaw_of_not_mem f₀ cs'.1 b₁' hb₁'] at heq
      rcases RedWord.cons.inj heq with ⟨hc₀, hb, hrest⟩
      have hc₁ := RedWord.nil.inj hrest
      exact ⟨Prod.ext hc₀ hc₁, hb⟩
  | n + 1, _, b, k, cs, cs', bs, bs', hbs, hbs', heq => by
      dsimp only [evalTuple, wordCoeffs, powObj, powSub] at cs cs' bs bs' hbs hbs' heq ⊢
      have hiff := SSet.Subcomplex.mem_unionProd_iff (SSet.Subcomplex.range u) (powSub u n) bs
      have hiff' := SSet.Subcomplex.mem_unionProd_iff (SSet.Subcomplex.range u) (powSub u n) bs'
      have hhead : bs.1 ∉ Set.range (u.app k) := fun h ↦ hbs (hiff.2 (Or.inr h))
      have htail : bs.2 ∉ (powSub u n).obj k := fun h ↦ hbs (hiff.2 (Or.inl h))
      have hhead' : bs'.1 ∉ Set.range (u.app k) := fun h ↦ hbs' (hiff'.2 (Or.inr h))
      have htail' : bs'.2 ∉ (powSub u n).obj k := fun h ↦ hbs' (hiff'.2 (Or.inl h))
      rw [RedWord.insertRaw_of_not_mem f₀ cs.1 bs.1 hhead,
        RedWord.insertRaw_of_not_mem f₀ cs'.1 bs'.1 hhead'] at heq
      rcases RedWord.cons.inj heq with ⟨hc₀, hb, hrest⟩
      obtain ⟨hcs, hbst⟩ :=
        evalTuple_inj_of_not_mem_powSub C u f₀ n y b k htail htail' hrest
      exact ⟨Prod.ext hc₀ hcs, Prod.ext hb hbst⟩

private lemma exists_evalTuple_of_len_eq (C : FixedObjCat O) (u : A ⟶ B) [Mono u]
    (f₀ : A ⟶ C.Hom x y) :
    ∀ (n : ℕ) (a b : O) (k : SimplexCategoryᵒᵖ) (w : RedWord C x y u k a b),
      w.len = n + 1 →
      ∃ (cs : (wordCoeffs C x y a b n).obj k) (bs : (powObj B n).obj k),
        bs ∉ (powSub u n).obj k ∧ evalTuple C u f₀ n a b k cs bs = w
  | 0, _, _, _, .nil _, h => absurd h (Nat.zero_ne_add_one 0)
  | 0, _, _, _, .cons c₀ b₁ hb₁ (.nil c₁), _ =>
      ⟨(c₀, c₁), b₁, hb₁, RedWord.insertRaw_of_not_mem f₀ c₀ b₁ hb₁ (.nil c₁)⟩
  | 0, _, _, _, .cons _ _ _ (.cons _ _ _ rest), h =>
      absurd (Nat.succ.inj h) (Nat.succ_ne_zero rest.len)
  | n + 1, _, _, _, .nil _, h => absurd h (Nat.zero_ne_add_one (n + 1))
  | n + 1, _, b, k, .cons c₀ b₁ hb₁ rest, h => by
      obtain ⟨cs', bs', hbs', heq⟩ :=
        exists_evalTuple_of_len_eq C u f₀ n y b k rest (Nat.succ.inj h)
      refine ⟨(c₀, cs'), (b₁, bs'), ?_, ?_⟩
      · intro hmem
        rcases (SSet.Subcomplex.mem_unionProd_iff (SSet.Subcomplex.range u)
          (powSub u n) (b₁, bs')).1 hmem with htail | hhead
        · exact hbs' htail
        · exact hb₁ hhead
      · dsimp only [evalTuple]
        rw [RedWord.insertRaw_of_not_mem f₀ c₀ b₁ hb₁, heq]

/-- Top attaching map `wordCoeffs n ⊗ powSub n ⟶ filtSub n`. -/
private noncomputable def glueTop (C : FixedObjCat O) (u : A ⟶ B) [Mono u]
    (f₀ : A ⟶ C.Hom x y) (a b : O) (n : ℕ) :
    wordCoeffs C x y a b n ⊗ ((powSub u n) : SSet.{u}) ⟶
      ((filtSub C u f₀ a b n) : SSet.{u}) where
  app k := ↾fun p ↦
    ⟨evalTuple C u f₀ n a b k p.1 p.2.1,
      mem_filtSub_iff.2 (evalTuple_len_le_of_mem_powSub C u f₀ n a b k p.1 p.2.1 p.2.2)⟩
  naturality _ _ θ := by
    ext p
    exact Subtype.ext (evalTuple_smap C u f₀ n a b θ p.1 p.2.1).symm

/-- Bottom attaching map `wordCoeffs n ⊗ powObj n ⟶ filtSub (n + 1)`. -/
private noncomputable def glueBot (C : FixedObjCat O) (u : A ⟶ B) [Mono u]
    (f₀ : A ⟶ C.Hom x y) (a b : O) (n : ℕ) :
    wordCoeffs C x y a b n ⊗ powObj B n ⟶ ((filtSub C u f₀ a b (n + 1)) : SSet.{u}) where
  app k := ↾fun p ↦
    ⟨evalTuple C u f₀ n a b k p.1 p.2,
      mem_filtSub_iff.2 (evalTuple_len_le C u f₀ n a b k p.1 p.2)⟩
  naturality _ _ θ := by
    ext p
    exact Subtype.ext (evalTuple_smap C u f₀ n a b θ p.1 p.2).symm

private lemma glue_sq_comm (C : FixedObjCat O) (u : A ⟶ B) [Mono u]
    (f₀ : A ⟶ C.Hom x y) (a b : O) (n : ℕ) :
    (wordCoeffs C x y a b n ◁ (powSub u n).ι) ≫ glueBot C u f₀ a b n =
      glueTop C u f₀ a b n ≫
        SSet.Subcomplex.homOfLE (filtSub_mono C u f₀ a b (Nat.le_succ n)) :=
  rfl

/-- Each filtration step `filtSub n ↪ filtSub (n + 1)` is a pushout of
`wordCoeffs n ◁ (powSub u n).ι` along `glueTop n`. -/
private theorem isPushout_filtSub_step (C : FixedObjCat O) (u : A ⟶ B) [Mono u]
    (f₀ : A ⟶ C.Hom x y) (a b : O) (n : ℕ) :
    IsPushout (wordCoeffs C x y a b n ◁ (powSub u n).ι) (glueTop C u f₀ a b n)
      (glueBot C u f₀ a b n)
      (SSet.Subcomplex.homOfLE (filtSub_mono C u f₀ a b (Nat.le_succ n))) := by
  classical
  have huniq : ∀ {k : SimplexCategoryᵒᵖ} {w : RedWord C x y u k a b} (hw : w.len ≤ n + 1)
      (hgt : ¬w.len ≤ n),
      ∃ p : (wordCoeffs C x y a b n).obj k × (powObj B n).obj k,
        p.2 ∉ (powSub u n).obj k ∧ evalTuple C u f₀ n a b k p.1 p.2 = w := fun {k w} hw hgt ↦ by
    have heq : w.len = n + 1 := Nat.le_antisymm hw (Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt))
    obtain ⟨cs, bs, hbs, h⟩ := exists_evalTuple_of_len_eq C u f₀ n a b k w heq
    exact ⟨(cs, bs), hbs, h⟩
  refine IsPushout.of_isColimit
    (PushoutCocone.IsColimit.mk (glue_sq_comm C u f₀ a b n)
      (fun s ↦
        { app k := ↾fun q ↦
            if hle : q.1.len ≤ n then s.inr.app k ⟨q.1, mem_filtSub_iff.2 hle⟩
            else s.inl.app k (huniq (mem_filtSub_iff.1 q.2) hle).choose
          naturality k₁ k₂ θ := by
            ext ⟨w, hw⟩
            have hwlen : w.len ≤ n + 1 := mem_filtSub_iff.1 hw
            by_cases hle : w.len ≤ n
            · have hle' : (w.smap f₀ θ).len ≤ n := (RedWord.smap_len_le f₀ θ w).trans hle
              change (if h : (w.smap f₀ θ).len ≤ n
                then s.inr.app k₂ ⟨w.smap f₀ θ, mem_filtSub_iff.2 h⟩ else _) =
                s.pt.map θ (if h : w.len ≤ n then s.inr.app k₁ ⟨w, mem_filtSub_iff.2 h⟩ else _)
              simp only [hle, hle', ↓reduceDIte]
              exact NatTrans.naturality_apply s.inr θ ⟨w, mem_filtSub_iff.2 hle⟩
            · let p := (huniq hwlen hle).choose
              have hp_not : p.2 ∉ (powSub u n).obj k₁ := (huniq hwlen hle).choose_spec.1
              have hp_eq : evalTuple C u f₀ n a b k₁ p.1 p.2 = w :=
                (huniq hwlen hle).choose_spec.2
              let cs' := (wordCoeffs C x y a b n).map θ p.1
              let bs' := (powObj B n).map θ p.2
              have hw' : evalTuple C u f₀ n a b k₂ cs' bs' = w.smap f₀ θ :=
                (evalTuple_smap C u f₀ n a b θ p.1 p.2).symm.trans
                  (congrArg (RedWord.smap f₀ θ) hp_eq)
              change (if h : (w.smap f₀ θ).len ≤ n
                then s.inr.app k₂ ⟨w.smap f₀ θ, mem_filtSub_iff.2 h⟩
                else s.inl.app k₂ (huniq ((RedWord.smap_len_le f₀ θ w).trans hwlen) h).choose) =
                s.pt.map θ (if h : w.len ≤ n then s.inr.app k₁ ⟨w, mem_filtSub_iff.2 h⟩
                  else s.inl.app k₁ p)
              simp only [hle, ↓reduceDIte]
              by_cases hbs' : bs' ∈ (powSub u n).obj k₂
              · have hle' : (w.smap f₀ θ).len ≤ n := by
                  rw [← hw']
                  exact evalTuple_len_le_of_mem_powSub C u f₀ n a b k₂ cs' bs' hbs'
                simp only [hle', ↓reduceDIte]
                have hcond : s.inl.app k₂ (cs', bs') =
                    s.inr.app k₂ ((glueTop C u f₀ a b n).app k₂ (cs', ⟨bs', hbs'⟩)) :=
                  ConcreteCategory.congr_hom (NatTrans.congr_app s.condition k₂)
                    ((cs', ⟨bs', hbs'⟩) :
                      (wordCoeffs C x y a b n ⊗ ((powSub u n) : SSet.{u})).obj k₂)
                have hsub : (⟨w.smap f₀ θ, mem_filtSub_iff.2 hle'⟩ :
                    (filtSub C u f₀ a b n).obj k₂) =
                    (glueTop C u f₀ a b n).app k₂ (cs', ⟨bs', hbs'⟩) := Subtype.ext hw'.symm
                rw [hsub]
                exact hcond.symm.trans (NatTrans.naturality_apply s.inl θ p)
              · have hlen' : (w.smap f₀ θ).len = n + 1 := by
                  rw [← hw']
                  exact evalTuple_len_eq_of_not_mem_powSub C u f₀ n a b k₂ cs' bs' hbs'
                have hle' : ¬(w.smap f₀ θ).len ≤ n := by
                  rw [hlen']; exact Nat.not_succ_le_self n
                simp only [hle', ↓reduceDIte]
                let q' := (huniq ((RedWord.smap_len_le f₀ θ w).trans hwlen) hle').choose
                have hq'_not : q'.2 ∉ (powSub u n).obj k₂ :=
                  (huniq ((RedWord.smap_len_le f₀ θ w).trans hwlen) hle').choose_spec.1
                have hq'_eq : evalTuple C u f₀ n a b k₂ q'.1 q'.2 = w.smap f₀ θ :=
                  (huniq ((RedWord.smap_len_le f₀ θ w).trans hwlen) hle').choose_spec.2
                obtain ⟨h1, h2⟩ := evalTuple_inj_of_not_mem_powSub C u f₀ n a b k₂
                  hq'_not hbs' (hq'_eq.trans hw'.symm)
                have hpair : q' = (cs', bs') := Prod.ext h1 h2
                change s.inl.app k₂ q' = s.pt.map θ (s.inl.app k₁ p)
                rw [hpair]
                exact NatTrans.naturality_apply s.inl θ p })
      (fun s ↦ by
        ext k ⟨cs, bs⟩
        by_cases hbs : bs ∈ (powSub u n).obj k
        · have hle : (evalTuple C u f₀ n a b k cs bs).len ≤ n :=
            evalTuple_len_le_of_mem_powSub C u f₀ n a b k cs bs hbs
          change (if h : (evalTuple C u f₀ n a b k cs bs).len ≤ n
            then s.inr.app k ⟨evalTuple C u f₀ n a b k cs bs, mem_filtSub_iff.2 h⟩ else _) =
            s.inl.app k (cs, bs)
          simp only [hle, ↓reduceDIte]
          have hcond : s.inl.app k (cs, bs) =
              s.inr.app k ((glueTop C u f₀ a b n).app k (cs, ⟨bs, hbs⟩)) :=
            ConcreteCategory.congr_hom (NatTrans.congr_app s.condition k)
              ((cs, ⟨bs, hbs⟩) : (wordCoeffs C x y a b n ⊗ ((powSub u n) : SSet.{u})).obj k)
          exact hcond.symm
        · have hlen : (evalTuple C u f₀ n a b k cs bs).len = n + 1 :=
            evalTuple_len_eq_of_not_mem_powSub C u f₀ n a b k cs bs hbs
          have hle : ¬(evalTuple C u f₀ n a b k cs bs).len ≤ n := by
            rw [hlen]; exact Nat.not_succ_le_self n
          let q := (huniq (evalTuple_len_le C u f₀ n a b k cs bs) hle).choose
          have hq_not : q.2 ∉ (powSub u n).obj k :=
            (huniq (evalTuple_len_le C u f₀ n a b k cs bs) hle).choose_spec.1
          have hq_eq : evalTuple C u f₀ n a b k q.1 q.2 = evalTuple C u f₀ n a b k cs bs :=
            (huniq (evalTuple_len_le C u f₀ n a b k cs bs) hle).choose_spec.2
          obtain ⟨h1, h2⟩ := evalTuple_inj_of_not_mem_powSub C u f₀ n a b k hq_not hbs hq_eq
          change (if h : (evalTuple C u f₀ n a b k cs bs).len ≤ n then _
            else s.inl.app k q) = s.inl.app k (cs, bs)
          simp only [hle, ↓reduceDIte]
          exact congrArg (s.inl.app k) (Prod.ext h1 h2))
      (fun s ↦ by
        ext k ⟨w, hw⟩
        have hle : w.len ≤ n := mem_filtSub_iff.1 hw
        change (if h : w.len ≤ n then s.inr.app k ⟨w, mem_filtSub_iff.2 h⟩ else _) =
          s.inr.app k ⟨w, hw⟩
        simp only [hle, ↓reduceDIte])
      (fun s m hm₁ hm₂ ↦ by
        ext k ⟨w, hw⟩
        have hwlen : w.len ≤ n + 1 := mem_filtSub_iff.1 hw
        by_cases hle : w.len ≤ n
        · change m.app k ⟨w, hw⟩ =
            if h : w.len ≤ n then s.inr.app k ⟨w, mem_filtSub_iff.2 h⟩ else _
          simp only [hle, ↓reduceDIte]
          exact ConcreteCategory.congr_hom (NatTrans.congr_app hm₂ k) ⟨w, mem_filtSub_iff.2 hle⟩
        · let p := (huniq hwlen hle).choose
          have hp_eq : evalTuple C u f₀ n a b k p.1 p.2 = w := (huniq hwlen hle).choose_spec.2
          change m.app k ⟨w, hw⟩ =
            if h : w.len ≤ n then s.inr.app k ⟨w, mem_filtSub_iff.2 h⟩ else s.inl.app k p
          simp only [hle, ↓reduceDIte]
          have hsub : (⟨w, hw⟩ : (filtSub C u f₀ a b (n + 1)).obj k) =
              (glueBot C u f₀ a b n).app k p := Subtype.ext hp_eq.symm
          rw [hsub]
          exact ConcreteCategory.congr_hom (NatTrans.congr_app hm₁ k) p))

end Filtration

/-! ### 4. Sequential Colimit Helpers on `SSet.{u}` -/

section ChainHelpers

private def subcomplexChainNat {X : SSet.{u}} (F : ℕ → X.Subcomplex)
    (hF : ∀ {n m : ℕ}, n ≤ m → F n ≤ F m) : ℕ ⥤ SSet.{u} where
  obj n := (F n : SSet.{u})
  map h := SSet.Subcomplex.homOfLE (hF (leOfHom h))
  map_id _ := rfl
  map_comp _ _ := rfl

private noncomputable def isColimit_subcomplexChainNat {X : SSet.{u}} (F : ℕ → X.Subcomplex)
    (hF : ∀ {n m : ℕ}, n ≤ m → F n ≤ F m)
    (hcov : ∀ k (x : X.obj k), ∃ n : ℕ, x ∈ (F n).obj k) :
    IsColimit (Cocone.mk X
      { app n := (F n).ι
        naturality _ _ _ := rfl } : Cocone (subcomplexChainNat F hF)) := by
  classical
  have hcompat (s : Cocone (subcomplexChainNat F hF)) (k : SimplexCategoryᵒᵖ) (x : X.obj k)
      {n₁ n₂ : ℕ} (hx₁ : x ∈ (F n₁).obj k) (hx₂ : x ∈ (F n₂).obj k) :
      (s.ι.app n₁).app k ⟨x, hx₁⟩ = (s.ι.app n₂).app k ⟨x, hx₂⟩ := by
    have h1 := ConcreteCategory.congr_hom
      (NatTrans.congr_app (s.w (homOfLE (le_max_left n₁ n₂))) k) ⟨x, hx₁⟩
    have h2 := ConcreteCategory.congr_hom
      (NatTrans.congr_app (s.w (homOfLE (le_max_right n₁ n₂))) k) ⟨x, hx₂⟩
    exact h1.symm.trans h2
  refine IsColimit.mk
    (fun s ↦
      { app k := ↾fun x ↦ (s.ι.app (hcov k x).choose).app k ⟨x, (hcov k x).choose_spec⟩
        naturality {k₁ k₂} θ := by
          ext x
          let n := (hcov k₁ x).choose
          have hx : x ∈ (F n).obj k₁ := (hcov k₁ x).choose_spec
          have hθx : X.map θ x ∈ (F n).obj k₂ := (F n).map θ hx
          have hnat := ConcreteCategory.congr_hom ((s.ι.app n).naturality θ) ⟨x, hx⟩
          exact (hcompat s k₂ (X.map θ x) (hcov k₂ (X.map θ x)).choose_spec hθx).trans hnat })
    (fun s n ↦ by ext k ⟨x, hx⟩; exact hcompat s k x (hcov k x).choose_spec hx)
    (fun s m hm ↦ by
      ext k x
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (hm (hcov k x).choose) k)
        ⟨x, (hcov k x).choose_spec⟩)

private def subcomplexChainULift {X : SSet.{u}} (F : ℕ → X.Subcomplex)
    (hF : ∀ {n m : ℕ}, n ≤ m → F n ≤ F m) : ULift.{u} ℕ ⥤ SSet.{u} where
  obj n := (F n.down : SSet.{u})
  map h := SSet.Subcomplex.homOfLE (hF (ULift.up_le.1 (leOfHom h)))
  map_id _ := rfl
  map_comp _ _ := rfl

private noncomputable def isColimit_subcomplexChainULift {X : SSet.{u}} (F : ℕ → X.Subcomplex)
    (hF : ∀ {n m : ℕ}, n ≤ m → F n ≤ F m)
    (hcov : ∀ k (x : X.obj k), ∃ n : ℕ, x ∈ (F n).obj k) :
    IsColimit (Cocone.mk X
      { app n := (F n.down).ι
        naturality _ _ _ := rfl } : Cocone (subcomplexChainULift F hF)) := by
  let hcNat := isColimit_subcomplexChainNat F hF hcov
  let toNatCoc (s : Cocone (subcomplexChainULift F hF)) : Cocone (subcomplexChainNat F hF) :=
    { pt := s.pt
      ι :=
        { app n := s.ι.app ⟨n⟩
          naturality _ _ h := s.ι.naturality (homOfLE (ULift.up_le.2 (leOfHom h))) } }
  refine IsColimit.mk
    (fun s ↦ hcNat.desc (toNatCoc s))
    (fun s ⟨n⟩ ↦ hcNat.fac (toNatCoc s) n)
    (fun s m hm ↦ hcNat.uniq (toNatCoc s) m fun n ↦ hm ⟨n⟩)

private lemma mono_whiskerLeft_sset (Z : SSet.{u}) {X Y : SSet.{u}} (i : X ⟶ Y) [Mono i] :
    Mono (Z ◁ i) := by
  rw [NatTrans.mono_iff_mono_app]
  intro k
  rw [mono_iff_injective]
  have hi := mono_app_injective i k
  intro p q hpq
  exact Prod.ext (congrArg (fun r : Z.obj k × Y.obj k ↦ r.1) hpq)
    (hi (congrArg (fun r : Z.obj k × Y.obj k ↦ r.2) hpq))

end ChainHelpers

/-! ### 5. Functoriality of `attachFreeArrow` for Gluing -/

section Functoriality

variable {O : Type u} {x y : O} {A B : SSet.{u}}

/-- Action of a fixed-object functor `g : C ⟶ C'` on reduced alternating words. -/
private def mapWord {C C' : FixedObjCat O} (g : C ⟶ C') {u : A ⟶ B}
    {k : SimplexCategoryᵒᵖ} {a b : O} :
    RedWord C x y u k a b → RedWord C' x y u k a b
  | .nil c => .nil ((g.map a b).app k c)
  | .cons c b₁ hb₁ rest => .cons ((g.map a x).app k c) b₁ hb₁ (mapWord g rest)

private lemma mapWord_len {C C' : FixedObjCat O} (g : C ⟶ C') {u : A ⟶ B}
    {k : SimplexCategoryᵒᵖ} {a b : O} (w : RedWord C x y u k a b) :
    (mapWord g w).len = w.len := by
  induction w with
  | nil _ => rfl
  | cons _ _ _ _ ih => exact congrArg Nat.succ ih

private lemma mapWord_lAct {C C' : FixedObjCat O} (g : C ⟶ C') {u : A ⟶ B}
    {k : SimplexCategoryᵒᵖ} {a a' b : O} (c₀ : (C.Hom a a').obj k) (w : RedWord C x y u k a' b) :
    mapWord g (w.lAct c₀) = (mapWord g w).lAct ((g.map a a').app k c₀) := by
  cases w with
  | nil c => exact congrArg RedWord.nil (hom_degComp g k c₀ c)
  | cons c b₁ hb₁ rest =>
      exact congrArg (fun c' ↦ RedWord.cons c' b₁ hb₁ (mapWord g rest))
        (hom_degComp g k c₀ c)

private lemma mapWord_insertRaw {C C' : FixedObjCat O} (g : C ⟶ C') {u : A ⟶ B} [Mono u]
    (f₀ : A ⟶ C.Hom x y) {k : SimplexCategoryᵒᵖ} {a b : O}
    (c : (C.Hom a x).obj k) (b₁ : B.obj k) (rest : RedWord C x y u k y b) :
    mapWord g (RedWord.insertRaw f₀ c b₁ rest) =
      RedWord.insertRaw (f₀ ≫ g.map x y) ((g.map a x).app k c) b₁ (mapWord g rest) := by
  by_cases h : b₁ ∈ Set.range (u.app k)
  · rcases h with ⟨a₁, rfl⟩
    rw [RedWord.insertRaw_of_mem, RedWord.insertRaw_of_mem, mapWord_lAct, hom_degComp g k]
    rfl
  · rw [RedWord.insertRaw_of_not_mem f₀ c b₁ h rest,
      RedWord.insertRaw_of_not_mem (f₀ ≫ g.map x y) _ b₁ h _, mapWord]

private lemma mapWord_smap {C C' : FixedObjCat O} (g : C ⟶ C') {u : A ⟶ B} [Mono u]
    (f₀ : A ⟶ C.Hom x y) {k₁ k₂ : SimplexCategoryᵒᵖ} (θ : k₁ ⟶ k₂)
    {a b : O} (w : RedWord C x y u k₁ a b) :
    mapWord g (w.smap f₀ θ) = (mapWord g w).smap (f₀ ≫ g.map x y) θ := by
  induction w with
  | nil c => exact congrArg RedWord.nil (NatTrans.naturality_apply (g.map _ _) θ c)
  | cons c b₁ hb₁ rest ih =>
      rw [RedWord.smap, mapWord_insertRaw, ih, mapWord, RedWord.smap,
        NatTrans.naturality_apply (g.map _ x) θ c]

private lemma mapWord_comp {C C' : FixedObjCat O} (g : C ⟶ C') {u : A ⟶ B}
    {k : SimplexCategoryᵒᵖ} {a b d : O}
    (w₁ : RedWord C x y u k a b) (w₂ : RedWord C x y u k b d) :
    mapWord g (w₁.comp w₂) = (mapWord g w₁).comp (mapWord g w₂) := by
  induction w₁ with
  | nil c => exact mapWord_lAct g c w₂
  | cons c b₁ hb₁ rest ih => exact congrArg (RedWord.cons _ b₁ hb₁) (ih w₂)

/-- Induced morphism `attachFreeArrow C u f₀ ⟶ attachFreeArrow C' u (f₀ ≫ g.map x y)`. -/
private noncomputable def attachMap {C C' : FixedObjCat O} (g : C ⟶ C') (u : A ⟶ B) [Mono u]
    (f₀ : A ⟶ C.Hom x y) :
    attachFreeArrow C u f₀ ⟶ attachFreeArrow C' u (f₀ ≫ g.map x y) where
  map a b :=
    { app k := ↾fun w ↦ mapWord g w
      naturality _ _ θ := by ext w; exact mapWord_smap g f₀ θ w }
  map_id a := by ext k _; exact congrArg RedWord.nil (hom_degId g k a)
  map_comp _ _ _ := by ext k p; exact mapWord_comp g p.1 p.2

private lemma attachInr_comp_attachMap {C C' : FixedObjCat O} (g : C ⟶ C') (u : A ⟶ B) [Mono u]
    (f₀ : A ⟶ C.Hom x y) :
    attachInr C u f₀ ≫ attachMap g u f₀ = attachInr C' u (f₀ ≫ g.map x y) := by
  apply ((freeArrowAdj O x y).homEquiv B _).injective
  rw [Adjunction.homEquiv_naturality_right]
  dsimp only [attachInr]
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  ext k b₁
  change mapWord g (RedWord.insertRaw f₀ (degId C k x) b₁ (.nil (degId C k y))) =
    RedWord.insertRaw (f₀ ≫ g.map x y) (degId C' k x) b₁ (.nil (degId C' k y))
  rw [mapWord_insertRaw, hom_degId g k x, mapWord, hom_degId g k y]

private lemma attachInl_comp_attachMap {C C' : FixedObjCat O} (g : C ⟶ C') (u : A ⟶ B) [Mono u]
    (f₀ : A ⟶ C.Hom x y) :
    attachInl C u f₀ ≫ attachMap g u f₀ = g ≫ attachInl C' u (f₀ ≫ g.map x y) :=
  hom_ext fun _ _ ↦ by ext _ _; rfl

/-- Induced morphism on the `n`-th coefficient product `wordCoeffs`. -/
private def wordCoeffsMap {C C' : FixedObjCat O} (g : C ⟶ C') (x y a b : O) :
    ∀ n : ℕ, wordCoeffs C x y a b n ⟶ wordCoeffs C' x y a b n
  | 0 => g.map a x ⊗ₘ g.map y b
  | n + 1 => g.map a x ⊗ₘ wordCoeffsMap g x y y b n

private lemma weakEquivalence_wordCoeffsMap {C C' : FixedObjCat O} (g : C ⟶ C')
    (hg : ∀ a b : O, WeakEquivalence (g.map a b)) (x y a b : O) :
    ∀ n : ℕ, WeakEquivalence (wordCoeffsMap g x y a b n)
  | 0 =>
      let _ := hg a x; let _ := hg y b
      SSet.modelCategoryQuillen.weakEquivalence_tensorHom (g.map a x) (g.map y b)
  | n + 1 =>
      let _ := hg a x
      let _ := weakEquivalence_wordCoeffsMap g hg x y y b n
      SSet.modelCategoryQuillen.weakEquivalence_tensorHom (g.map a x)
        (wordCoeffsMap g x y y b n)

private lemma mapWord_evalTuple {C C' : FixedObjCat O} (g : C ⟶ C') (u : A ⟶ B) [Mono u]
    (f₀ : A ⟶ C.Hom x y) :
    ∀ (n : ℕ) (a b : O) (k : SimplexCategoryᵒᵖ)
      (cs : (wordCoeffs C x y a b n).obj k) (bs : (powObj B n).obj k),
      mapWord g (evalTuple C u f₀ n a b k cs bs) =
        evalTuple C' u (f₀ ≫ g.map x y) n a b k ((wordCoeffsMap g x y a b n).app k cs) bs
  | 0, _, _, _, cs, b₁ => by
      dsimp only [evalTuple, wordCoeffs, powObj, wordCoeffsMap] at cs b₁ ⊢
      exact mapWord_insertRaw (u := u) g f₀ cs.1 b₁ (.nil cs.2)
  | n + 1, _, b, k, cs, bs => by
      dsimp only [evalTuple, wordCoeffs, powObj, wordCoeffsMap] at cs bs ⊢
      rw [mapWord_insertRaw (u := u), mapWord_evalTuple g u f₀ n y b k cs.2 bs.2]
      rfl

/-- Induced morphism on the `n`-th filtration subcomplex. -/
private noncomputable def filtMap {C C' : FixedObjCat O} (g : C ⟶ C') (u : A ⟶ B) [Mono u]
    (f₀ : A ⟶ C.Hom x y) (a b : O) (n : ℕ) :
    ((filtSub C u f₀ a b n) : SSet.{u}) ⟶
      ((filtSub C' u (f₀ ≫ g.map x y) a b n) : SSet.{u}) where
  app k := ↾fun p ↦
    ⟨mapWord g p.1, mem_filtSub_iff.2 ((mapWord_len g p.1).trans_le (mem_filtSub_iff.1 p.2))⟩
  naturality _ _ θ := by ext p; exact Subtype.ext (mapWord_smap g f₀ θ p.1)

private lemma weakEquivalence_filtMap {C C' : FixedObjCat O} (g : C ⟶ C') (u : A ⟶ B) [Mono u]
    (f₀ : A ⟶ C.Hom x y) (hg : ∀ a b : O, WeakEquivalence (g.map a b)) (a b : O) :
    ∀ n : ℕ, WeakEquivalence (filtMap g u f₀ a b n)
  | 0 => by
      have hfac : filtMap g u f₀ a b 0 =
          (filtSubZeroIso C u f₀ a b).inv ≫ g.map a b ≫
            (filtSubZeroIso C' u (f₀ ≫ g.map x y) a b).hom := by
        ext k ⟨w, hw⟩
        cases w with
        | nil _ => rfl
        | cons _ _ _ rest => exact absurd (mem_filtSub_iff.1 hw) (Nat.not_succ_le_zero rest.len)
      have _ := hg a b
      rw [hfac]
      infer_instance
  | n + 1 => by
      have _ : WeakEquivalence (wordCoeffsMap g x y a b n) :=
        weakEquivalence_wordCoeffsMap g hg x y a b n
      have _ : WeakEquivalence (wordCoeffsMap g x y a b n ▷ ((powSub u n) : SSet.{u})) :=
        SSet.modelCategoryQuillen.weakEquivalence_whiskerRight _ _
      have _ : WeakEquivalence (wordCoeffsMap g x y a b n ▷ powObj B n) :=
        SSet.modelCategoryQuillen.weakEquivalence_whiskerRight _ _
      have _ : WeakEquivalence (filtMap g u f₀ a b n) :=
        weakEquivalence_filtMap g u f₀ hg a b n
      have _ : Mono (wordCoeffs C x y a b n ◁ (powSub u n).ι) :=
        mono_whiskerLeft_sset _ (powSub u n).ι
      have _ : Mono (wordCoeffs C' x y a b n ◁ (powSub u n).ι) :=
        mono_whiskerLeft_sset _ (powSub u n).ι
      have _ : Cofibration (wordCoeffs C x y a b n ◁ (powSub u n).ι) :=
        (cofibration_iff _).2 (monomorphisms.infer_property _)
      have _ : Cofibration (wordCoeffs C' x y a b n ◁ (powSub u n).ι) :=
        (cofibration_iff _).2 (monomorphisms.infer_property _)
      exact weakEquivalence_of_isPushout_gluing
        (w_A := wordCoeffsMap g x y a b n ▷ ((powSub u n) : SSet.{u}))
        (w_B := wordCoeffsMap g x y a b n ▷ powObj B n)
        (w_X := filtMap g u f₀ a b n)
        (w_P := filtMap g u f₀ a b (n + 1))
        (isPushout_filtSub_step C u f₀ a b n)
        (isPushout_filtSub_step C' u (f₀ ≫ g.map x y) a b n)
        (MonoidalCategory.whisker_exchange (wordCoeffsMap g x y a b n) (powSub u n).ι).symm
        (by ext k p; exact Subtype.ext (mapWord_evalTuple g u f₀ n a b k p.1 p.2.1))
        (by ext k p; exact Subtype.ext (mapWord_evalTuple g u f₀ n a b k p.1 p.2))
        (by ext _ _; rfl)

end Functoriality

/-! ### 6. Main Pushout Theorems for `FixedObjCat O` -/

/-- Every mapping-space component `i'.map a b` of a pushout of a free single-arrow monomorphism
`(freeArrowCatFunctor O x y).map u` is a monomorphism in `SSet.{u}`. -/
theorem mono_map_of_isPushout_freeArrow {O : Type u} {x y : O} {A B : SSet.{u}}
    (u : A ⟶ B) [Mono u] {C D : FixedObjCat O}
    {f : (freeArrowCatFunctor O x y).obj A ⟶ C}
    {f' : (freeArrowCatFunctor O x y).obj B ⟶ D} {i' : C ⟶ D}
    (hpo : IsPushout ((freeArrowCatFunctor O x y).map u) f f' i') (a b : O) :
    Mono (i'.map a b) := by
  let f₀ := (freeArrowAdj O x y).homEquiv A C f
  let e : attachFreeArrow C u f₀ ≅ D :=
    (isPushout_attachFreeArrow C u f).isoIsPushout _ _ hpo
  have he : (attachInl C u f₀).map a b ≫ e.hom.map a b = i'.map a b :=
    congrArg (fun φ : C ⟶ D ↦ φ.map a b)
      ((isPushout_attachFreeArrow C u f).inr_isoIsPushout_hom _ _ hpo)
  have _ : IsIso (e.hom.map a b) := (evalHom O a b).map_isIso e.hom
  have _ : Mono ((attachInl C u f₀).map a b) := by
    rw [← filtSubZeroIso_hom_comp_ι C u f₀ a b]
    exact mono_comp _ _
  rw [← he]
  exact mono_comp _ _

/-- Every mapping-space component `i'.map a b` of a pushout of a free single-arrow anodyne
extension `(freeArrowCatFunctor O x y).map u` is an anodyne extension in `SSet.{u}`. -/
theorem anodyneExtensions_map_of_isPushout_freeArrow {O : Type u} {x y : O} {A B : SSet.{u}}
    (u : A ⟶ B) (hu : SSet.anodyneExtensions u) {C D : FixedObjCat O}
    {f : (freeArrowCatFunctor O x y).obj A ⟶ C}
    {f' : (freeArrowCatFunctor O x y).obj B ⟶ D} {i' : C ⟶ D}
    (hpo : IsPushout ((freeArrowCatFunctor O x y).map u) f f' i') (a b : O) :
    SSet.anodyneExtensions (i'.map a b) := by
  have _ : Mono u := SSet.anodyneExtensions_le_monomorphisms u hu
  let f₀ := (freeArrowAdj O x y).homEquiv A C f
  let F := subcomplexChainNat (filtSub C u f₀ a b) (fun h ↦ filtSub_mono C u f₀ a b h)
  let tc : SSet.anodyneExtensions.TransfiniteCompositionOfShape ℕ
      (filtSub C u f₀ a b 0).ι :=
    { F := F
      isoBot := Iso.refl _
      incl :=
        { app n := (filtSub C u f₀ a b n).ι
          naturality _ _ _ := rfl }
      isColimit := isColimit_subcomplexChainNat (filtSub C u f₀ a b)
        (fun h ↦ filtSub_mono C u f₀ a b h) (filtSub_covers C u f₀ a b)
      fac := Category.id_comp _
      map_mem := fun n _ ↦ by
        have hstep := SSet.anodyneExtensions.whiskerLeft
          (anodyneExtensions_powSub_ι u hu n) (wordCoeffs C x y a b n)
        exact SSet.anodyneExtensions.of_isPushout
          (isPushout_filtSub_step C u f₀ a b n).flip hstep }
  have hι0 : SSet.anodyneExtensions (filtSub C u f₀ a b 0).ι :=
    SSet.anodyneExtensions.transfiniteCompositionsOfShape_le ℕ _ ⟨tc⟩
  have hinl : SSet.anodyneExtensions ((attachInl C u f₀).map a b) := by
    rw [← filtSubZeroIso_hom_comp_ι C u f₀ a b]
    exact SSet.anodyneExtensions.comp_mem _ _
      (SSet.anodyneExtensions.of_isIso (filtSubZeroIso C u f₀ a b).hom) hι0
  let e : attachFreeArrow C u f₀ ≅ D :=
    (isPushout_attachFreeArrow C u f).isoIsPushout _ _ hpo
  have he : (attachInl C u f₀).map a b ≫ e.hom.map a b = i'.map a b :=
    congrArg (fun φ : C ⟶ D ↦ φ.map a b)
      ((isPushout_attachFreeArrow C u f).inr_isoIsPushout_hom _ _ hpo)
  have _ : IsIso (e.hom.map a b) := (evalHom O a b).map_isIso e.hom
  rw [← he]
  exact SSet.anodyneExtensions.comp_mem _ _ hinl
    (SSet.anodyneExtensions.of_isIso (e.hom.map a b))

/-- Gluing invariance of Kan–Quillen weak equivalences along pushouts of a free single-arrow
monomorphism `(freeArrowCatFunctor O x y).map u`. -/
theorem weakEquivalence_of_isPushout_freeArrow_gluing {O : Type u} {x y : O} {A B : SSet.{u}}
    (u : A ⟶ B) [Mono u] {C D C' D' : FixedObjCat O}
    {f : (freeArrowCatFunctor O x y).obj A ⟶ C}
    {f' : (freeArrowCatFunctor O x y).obj B ⟶ D} {i' : C ⟶ D} {g : C ⟶ C'}
    {f'' : (freeArrowCatFunctor O x y).obj B ⟶ D'} {i'' : C' ⟶ D'} {g' : D ⟶ D'}
    (hpo₁ : IsPushout ((freeArrowCatFunctor O x y).map u) f f' i')
    (hpo₂ : IsPushout ((freeArrowCatFunctor O x y).map u) (f ≫ g) f'' i'')
    (hg₁ : f' ≫ g' = f'') (hg₂ : i' ≫ g' = g ≫ i'')
    (hg : ∀ a b : O, WeakEquivalence (g.map a b)) (a b : O) :
    WeakEquivalence (g'.map a b) := by
  let f₀ := (freeArrowAdj O x y).homEquiv A C f
  have hf₀' : (freeArrowAdj O x y).homEquiv A C' (f ≫ g) = f₀ ≫ g.map x y :=
    Adjunction.homEquiv_naturality_right _ _ _
  let α : subcomplexChainULift (filtSub C u f₀ a b) (fun h ↦ filtSub_mono C u f₀ a b h) ⟶
      subcomplexChainULift (filtSub C' u (f₀ ≫ g.map x y) a b)
        (fun h ↦ filtSub_mono C' u (f₀ ≫ g.map x y) a b h) :=
    { app n := filtMap g u f₀ a b n.down
      naturality _ _ _ := by ext _ _; rfl }
  have hcolim : WeakEquivalence ((attachMap g u f₀).map a b) :=
    SSet.modelCategoryQuillen.weakEquivalence_colimit_map_of_mono
      (isColimit_subcomplexChainULift (filtSub C u f₀ a b)
        (fun h ↦ filtSub_mono C u f₀ a b h) (filtSub_covers C u f₀ a b))
      (isColimit_subcomplexChainULift (filtSub C' u (f₀ ≫ g.map x y) a b)
        (fun h ↦ filtSub_mono C' u (f₀ ≫ g.map x y) a b h)
        (filtSub_covers C' u (f₀ ≫ g.map x y) a b))
      (fun _ _ _ ↦ by dsimp [subcomplexChainULift]; infer_instance)
      (fun _ _ _ ↦ by dsimp [subcomplexChainULift]; infer_instance)
      α (fun n ↦ weakEquivalence_filtMap g u f₀ hg a b n.down)
      ((attachMap g u f₀).map a b) (fun _ ↦ rfl)
  let e₁ : attachFreeArrow C u f₀ ≅ D :=
    (isPushout_attachFreeArrow C u f).isoIsPushout _ _ hpo₁
  have hpo₂' : IsPushout ((freeArrowCatFunctor O x y).map u) (f ≫ g)
      (attachInr C' u (f₀ ≫ g.map x y)) (attachInl C' u (f₀ ≫ g.map x y)) :=
    hf₀' ▸ isPushout_attachFreeArrow C' u (f ≫ g)
  let e₂ : attachFreeArrow C' u (f₀ ≫ g.map x y) ≅ D' :=
    hpo₂'.isoIsPushout _ _ hpo₂
  have hsq : e₁.hom ≫ g' = attachMap g u f₀ ≫ e₂.hom := by
    apply (isPushout_attachFreeArrow C u f).hom_ext
    · rw [← Category.assoc, (isPushout_attachFreeArrow C u f).inl_isoIsPushout_hom, hg₁,
        ← Category.assoc, attachInr_comp_attachMap, hpo₂'.inl_isoIsPushout_hom]
    · rw [← Category.assoc, (isPushout_attachFreeArrow C u f).inr_isoIsPushout_hom, hg₂,
        ← Category.assoc, attachInl_comp_attachMap, Category.assoc, hpo₂'.inr_isoIsPushout_hom]
  have hfac : g'.map a b =
      e₁.inv.map a b ≫ (attachMap g u f₀).map a b ≫ e₂.hom.map a b := by
    have h1 : g' = e₁.inv ≫ attachMap g u f₀ ≫ e₂.hom := by
      rw [← hsq, Iso.inv_hom_id_assoc]
    exact congrArg (fun φ : D ⟶ D' ↦ φ.map a b) h1
  have _ : IsIso (e₁.inv.map a b) := (evalHom O a b).map_isIso e₁.inv
  have _ : IsIso (e₂.hom.map a b) := (evalHom O a b).map_isIso e₂.hom
  rw [hfac]
  infer_instance

end CategoryTheory.EnrichedCat.FixedObjCat
