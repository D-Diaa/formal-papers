module

public import PaperLib.CategoryTheory.HigherToposAlgebra.ModelEquivalence.JoyalTrivialFibration

/-!
# Countable Subcomplex Closure for Joyal Trivial Cofibrations

This module constructs an explicit `ℕ`-step small-object factorization for the generating family
`K₀` of inner horn inclusions `Λ[n + 2, i] ↪ Δ[n + 2]` together with the vertex inclusion
`codiscreteBoolVert₀ : Δ[0] ↪ codiscreteBool`, and uses it to prove the countable subcomplex
detection theorem (Lurie, *Higher Topos Theory*, Proposition 2.2.5.7 / Cisinski, Lemma 3.3.2):
every proper Joyal trivial cofibration `A < B` contains a countable subcomplex `B₀ ≤ B` not
contained in `A` such that `A ⊓ B₀ ↪ B₀` is a Joyal weak equivalence.

## Main declarations

* `SSet.IsCountableSSet`: a simplicial set with countably many simplices in each dimension.
* `SSet.K₀Gen`, `SSet.k0MorphismProperty`: the generating family consisting of all inner horn
  inclusions together with `codiscreteBoolVert₀`.
* `SSet.categoricalFibration_iff_rlp_k0`: over a quasicategory, categorical fibrations are
  precisely the maps with the right lifting property against `k0MorphismProperty`.
* `SSet.exists_countable_joyalTrivCof_subcomplex`: countable subcomplex closure for Joyal trivial
  cofibrations.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite
open scoped Simplicial

namespace SSet

/-! ### 1. Countable Simplicial Sets and Finite Generation of Horns/Boundaries -/

section CountableAPI

/-- A simplicial set is countable when its type of simplices in every dimension is countable. -/
def IsCountableSSet (X : SSet.{u}) : Prop :=
  ∀ d : SimplexCategoryᵒᵖ, Countable (X.obj d)

lemma isCountableSSet_iff_countable_set {X : SSet.{u}} (S : X.Subcomplex) :
    IsCountableSSet (S : SSet.{u}) ↔ ∀ d : SimplexCategoryᵒᵖ, (S.obj d).Countable := by
  refine forall_congr' fun d ↦ ?_
  change Countable (S.obj d) ↔ (S.obj d).Countable
  exact Set.countable_coe_iff.symm

lemma isCountableSSet_bot (X : SSet.{u}) : IsCountableSSet ((⊥ : X.Subcomplex) : SSet.{u}) := by
  rw [isCountableSSet_iff_countable_set]; intro d; exact Set.countable_empty

lemma isCountableSSet_sup {X : SSet.{u}} {S T : X.Subcomplex}
    (hS : IsCountableSSet (S : SSet.{u})) (hT : IsCountableSSet (T : SSet.{u})) :
    IsCountableSSet ((S ⊔ T : X.Subcomplex) : SSet.{u}) := by
  rw [isCountableSSet_iff_countable_set] at hS hT ⊢
  intro d; exact (hS d).union (hT d)

lemma isCountableSSet_iSup_nat {X : SSet.{u}} (S : ℕ → X.Subcomplex)
    (hS : ∀ k, IsCountableSSet ((S k) : SSet.{u})) :
    IsCountableSSet ((⨆ k, S k : X.Subcomplex) : SSet.{u}) := by
  rw [isCountableSSet_iff_countable_set]
  intro d
  have h1 : (⨆ k, S k).obj d = ⋃ k, (S k).obj d := by
    ext x; simp [Subfunctor.iSup_obj]
  rw [h1]
  exact Set.countable_iUnion fun k ↦ (isCountableSSet_iff_countable_set (S k)).1 (hS k) d

lemma isCountableSSet_of_mono {X Y : SSet.{u}} (f : X ⟶ Y) [Mono f]
    (hY : IsCountableSSet Y) : IsCountableSSet X := by
  intro d
  have hinj : Function.Injective (f.app d) :=
    (mono_iff_injective (f.app d)).1 ((NatTrans.mono_iff_mono_app f).1 inferInstance d)
  have : Countable (Y.obj d) := hY d
  exact hinj.countable

lemma isCountableSSet_le {X : SSet.{u}} {S T : X.Subcomplex} (hST : S ≤ T)
    (hT : IsCountableSSet (T : SSet.{u})) : IsCountableSSet (S : SSet.{u}) := by
  rw [isCountableSSet_iff_countable_set] at hT ⊢
  intro d; exact (hT d).mono (hST d)

lemma isCountableSSet_image {X Y : SSet.{u}} (S : X.Subcomplex) (f : X ⟶ Y)
    (hS : IsCountableSSet (S : SSet.{u})) :
    IsCountableSSet ((S.image f : Y.Subcomplex) : SSet.{u}) := by
  rw [isCountableSSet_iff_countable_set] at hS ⊢
  intro d; exact (hS d).image (f.app d)

lemma isCountableSSet_range {X Y : SSet.{u}} (f : X ⟶ Y) (hX : IsCountableSSet X) :
    IsCountableSSet ((Subcomplex.range f : Y.Subcomplex) : SSet.{u}) := by
  rw [isCountableSSet_iff_countable_set]
  intro d
  have : Countable (X.obj d) := hX d
  exact Set.countable_range (f.app d)

lemma isCountableSSet_preimage_of_mono {X Y : SSet.{u}} (S : Y.Subcomplex) (f : X ⟶ Y) [Mono f]
    (hS : IsCountableSSet (S : SSet.{u})) :
    IsCountableSSet ((S.preimage f : X.Subcomplex) : SSet.{u}) := by
  rw [isCountableSSet_iff_countable_set] at hS ⊢
  intro d
  have hinj : Function.Injective (f.app d) :=
    (mono_iff_injective (f.app d)).1 ((NatTrans.mono_iff_mono_app f).1 inferInstance d)
  exact (hS d).preimage hinj

lemma countable_simplexCategory : Countable SimplexCategory := by
  have hinj : Function.Injective (fun d : SimplexCategory ↦ d.len) := by
    intro d₁ d₂ h; cases d₁; cases d₂; cases h; rfl
  exact hinj.countable

lemma countable_simplexHom (d₁ d₂ : SimplexCategory) : Countable (d₁ ⟶ d₂) := by
  have hinj : Function.Injective (fun θ : d₁ ⟶ d₂ ↦ (fun j ↦ θ.toOrderHom j)) := by
    intro θ₁ θ₂ h
    exact SimplexCategory.Hom.ext θ₁ θ₂ (OrderHom.ext _ _ h)
  exact hinj.countable

lemma isCountableSSet_stdSimplex (n : ℕ) : IsCountableSSet (Δ[n] : SSet.{u}) := by
  intro d
  have : Countable (d.unop ⟶ ⦋n⦌) := countable_simplexHom d.unop ⦋n⦌
  exact stdSimplex.objEquiv.injective.countable

lemma isCountableSSet_codiscreteBool : IsCountableSSet codiscreteBool.{u} := by
  intro d
  change Countable ((nerve (Codiscrete (ULift.{u} Bool))).obj (op ⦋d.unop.len⦌))
  exact (Codiscrete.equivFun (X := ULift.{u} Bool) (n := d.unop.len)).injective.countable

/-- Subcomplex generated by a family of sets of simplices in `X`. -/
def genSubcomplex {X : SSet.{u}} (P : ∀ d : SimplexCategoryᵒᵖ, Set (X.obj d)) :
    X.Subcomplex where
  obj d := { y | ∃ (d₀ : SimplexCategoryᵒᵖ) (θ : d₀ ⟶ d) (x : X.obj d₀),
    x ∈ P d₀ ∧ X.map θ x = y }
  map {d₁ d₂} φ := by
    rintro y ⟨d₀, θ, x, hx, rfl⟩
    exact ⟨d₀, θ ≫ φ, x, hx, by rw [Functor.map_comp, CategoryTheory.comp_apply]⟩

lemma le_genSubcomplex {X : SSet.{u}} (P : ∀ d, Set (X.obj d))
    {d : SimplexCategoryᵒᵖ} {x : X.obj d} (hx : x ∈ P d) :
    x ∈ (genSubcomplex P).obj d :=
  ⟨d, 𝟙 d, x, hx, by simp⟩

lemma genSubcomplex_le_iff {X : SSet.{u}} (P : ∀ d, Set (X.obj d)) (S : X.Subcomplex) :
    genSubcomplex P ≤ S ↔ ∀ d, P d ⊆ S.obj d := by
  constructor
  · intro h d x hx; exact h d (le_genSubcomplex P hx)
  · intro h d y ⟨d₀, θ, x, hx, hy⟩; rw [← hy]; exact S.map θ (h d₀ hx)

lemma isCountableSSet_genSubcomplex {X : SSet.{u}} (P : ∀ d, Set (X.obj d))
    (hP : ∀ d, (P d).Countable) : IsCountableSSet ((genSubcomplex P) : SSet.{u}) := by
  rw [isCountableSSet_iff_countable_set]
  intro d
  have : Countable SimplexCategory := countable_simplexCategory
  have : Countable SimplexCategoryᵒᵖ := Opposite.unop_injective.countable
  let f : (Σ (d₀ : SimplexCategoryᵒᵖ), (d₀ ⟶ d) × P d₀) → X.obj d :=
    fun ⟨_, θ, x⟩ ↦ X.map θ x.1
  have hsub : (genSubcomplex P).obj d ⊆ Set.range f := by
    rintro y ⟨d₀, θ, x, hx, rfl⟩; exact ⟨⟨d₀, θ, ⟨x, hx⟩⟩, rfl⟩
  have hcnt : Countable (Σ (d₀ : SimplexCategoryᵒᵖ), (d₀ ⟶ d) × P d₀) := by
    refine @instCountableSigma _ _ _ fun d₀ ↦ ?_
    have : Countable (d.unop ⟶ d₀.unop) := countable_simplexHom d.unop d₀.unop
    have : Countable (d₀ ⟶ d) :=
      Function.Injective.countable (f := fun θ : d₀ ⟶ d ↦ θ.unop)
        (fun _ _ h ↦ Quiver.Hom.unop_inj h)
    have : Countable (P d₀) := Set.countable_coe_iff.2 (hP d₀)
    exact inferInstance
  exact (Set.countable_range f).mono hsub

/-- Every simplex of `Δ[m + 1]` missing vertex `j` factors through `stdSimplex.δ j`. -/
private lemma exists_comp_δ_of_notMem_range {m : ℕ} {d : SimplexCategory}
    (θ : d ⟶ ⦋m + 1⦌) (j : Fin (m + 2)) (hj : j ∉ Set.range θ.toOrderHom) :
    ∃ ψ : d ⟶ ⦋m⦌, ψ ≫ SimplexCategory.δ j = θ := by
  have hne : ∀ k : Fin (d.len + 1), θ.toOrderHom k ≠ j := fun k hk ↦ hj ⟨k, hk⟩
  let f : Fin (d.len + 1) → Fin (m + 1) := fun k ↦
    if hlt : (θ.toOrderHom k).1 < j.1 then
      ⟨(θ.toOrderHom k).1, by omega⟩
    else
      ⟨(θ.toOrderHom k).1 - 1, by
        have hk : (θ.toOrderHom k).1 < m + 2 := (θ.toOrderHom k).2
        have hneq : (θ.toOrderHom k).1 ≠ j.1 := fun heq ↦ hne k (Fin.ext heq)
        omega⟩
  have hmono : Monotone f := by
    intro a b hab
    have hθ : (θ.toOrderHom a).1 ≤ (θ.toOrderHom b).1 := θ.toOrderHom.monotone hab
    have hna : (θ.toOrderHom a).1 ≠ j.1 := fun heq ↦ hne a (Fin.ext heq)
    have hnb : (θ.toOrderHom b).1 ≠ j.1 := fun heq ↦ hne b (Fin.ext heq)
    dsimp only [f]
    split_ifs <;> exact Fin.mk_le_mk.2 (by omega)
  refine ⟨SimplexCategory.Hom.mk ⟨f, hmono⟩, SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ ?_)⟩
  funext k
  have hnk : (θ.toOrderHom k).1 ≠ j.1 := fun heq ↦ hne k (Fin.ext heq)
  change (j.succAbove (f k)) = θ.toOrderHom k
  apply Fin.ext
  dsimp only [f]
  split_ifs with hlt
  · rw [Fin.succAbove_of_castSucc_lt]
    · rfl
    · exact Fin.lt_def.2 hlt
  · rw [Fin.succAbove_of_le_castSucc]
    · change ((θ.toOrderHom k).1 - 1) + 1 = (θ.toOrderHom k).1; omega
    · exact Fin.le_def.2 (by change j.1 ≤ (θ.toOrderHom k).1 - 1; omega)

/-- The `j`-th face simplex of `∂Δ[m + 1]` as an `(m)`-simplex of `∂Δ[m + 1]`. -/
def boundaryFace (m : ℕ) (j : Fin (m + 2)) : (∂Δ[m + 1] : SSet.{u}) _⦋m⦌ :=
  ⟨stdSimplex.objEquiv.symm (SimplexCategory.δ j), by
    rw [mem_boundary_iff_notMem_range]
    refine ⟨j, fun ⟨k, hk⟩ ↦ ?_⟩
    exact Fin.succAbove_ne j k hk⟩

/-- Every simplex of `∂Δ[m + 1]` is a pullback of one of its `m + 2` faces `boundaryFace m j`. -/
lemma boundary_simplex_eq_map_face {m : ℕ} {d : SimplexCategoryᵒᵖ}
    (s : (∂Δ[m + 1] : SSet.{u}).obj d) :
    ∃ (j : Fin (m + 2)) (ψ : op ⦋m⦌ ⟶ d),
      (∂Δ[m + 1] : SSet.{u}).map ψ (boundaryFace m j) = s := by
  obtain ⟨j, hj⟩ := (mem_boundary_iff_notMem_range s.1).1 s.2
  obtain ⟨ψ, hψ⟩ := exists_comp_δ_of_notMem_range (stdSimplex.objEquiv s.1) j hj
  refine ⟨j, ψ.op, Subtype.ext ?_⟩
  apply stdSimplex.objEquiv.injective
  exact hψ

/-- The `j`-th face simplex of `Λ[n + 2, i]` for `j ≠ i`. -/
private def hornFace {n : ℕ} {i j : Fin (n + 3)} (hji : j ≠ i) :
    (Λ[n + 2, i] : SSet.{u}) _⦋n + 1⦌ :=
  ⟨stdSimplex.objEquiv.symm (SimplexCategory.δ j), by
    rw [horn_eq_iSup]
    simp only [Subfunctor.iSup_obj, Set.mem_iUnion]
    refine ⟨⟨j, hji⟩, ?_⟩
    rw [stdSimplex.face_obj]
    intro x hx
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.top_eq_univ] at hx
    rcases hx with ⟨k, rfl⟩
    simp only [Finset.mem_compl, Finset.mem_singleton]
    exact Fin.succAbove_ne j k⟩

/-- Every simplex of `Λ[n + 2, i]` is a pullback of one of its faces `hornFace hji`. -/
private lemma horn_simplex_eq_map_face {n : ℕ} {i : Fin (n + 3)} {d : SimplexCategoryᵒᵖ}
    (s : (Λ[n + 2, i] : SSet.{u}).obj d) :
    ∃ (j : Fin (n + 3)) (hji : j ≠ i) (ψ : op ⦋n + 1⦌ ⟶ d),
      (Λ[n + 2, i] : SSet.{u}).map ψ (hornFace hji) = s := by
  have hs : s.1 ∈ (⨆ j : ({i}ᶜ : Set (Fin (n + 3))), stdSimplex.face {j.1}ᶜ).obj d := by
    rw [← horn_eq_iSup]; exact s.2
  simp only [Subfunctor.iSup_obj, Set.mem_iUnion] at hs
  obtain ⟨⟨j, hji⟩, hmem⟩ := hs
  rw [stdSimplex.face_obj] at hmem
  have hj : j ∉ Set.range (stdSimplex.objEquiv s.1).toOrderHom := by
    rintro ⟨k, hk⟩
    have h1 : j ∈ ({j}ᶜ : Finset (Fin (n + 3))) :=
      hmem (by rw [Finset.top_eq_univ, Finset.mem_image]; exact ⟨k, Finset.mem_univ k, hk⟩)
    simp at h1
  obtain ⟨ψ, hψ⟩ := exists_comp_δ_of_notMem_range (stdSimplex.objEquiv s.1) j hj
  refine ⟨j, hji, ψ.op, Subtype.ext ?_⟩
  apply stdSimplex.objEquiv.injective
  exact hψ

/-- Morphisms from `∂Δ[n]` into a countable simplicial set form a countable type. -/
lemma countable_hom_boundary {X : SSet.{u}} (hX : IsCountableSSet X) (n : ℕ) :
    Countable ((∂Δ[n] : SSet.{u}) ⟶ X) := by
  cases n with
  | zero =>
    have hinit : IsInitial (∂Δ[0] : SSet.{u}) :=
      Subcomplex.isInitialBot.ofIso (Subcomplex.eqToIso boundary_zero).symm
    have hsub : Subsingleton ((∂Δ[0] : SSet.{u}) ⟶ X) := ⟨fun f g ↦ hinit.hom_ext f g⟩
    exact inferInstance
  | succ m =>
    have hinj : Function.Injective
        (fun f : (∂Δ[m + 1] : SSet.{u}) ⟶ X ↦
          fun j : Fin (m + 2) ↦ f.app (op ⦋m⦌) (boundaryFace m j)) := by
      intro f₁ f₂ h
      apply NatTrans.ext; funext d; ext s
      obtain ⟨j, ψ, rfl⟩ := boundary_simplex_eq_map_face s
      change f₁.app d ((∂Δ[m + 1] : SSet.{u}).map ψ (boundaryFace m j)) =
        f₂.app d ((∂Δ[m + 1] : SSet.{u}).map ψ (boundaryFace m j))
      rw [NatTrans.naturality_apply f₁, NatTrans.naturality_apply f₂]
      exact congrArg (X.map ψ) (congrFun h j)
    have : Countable (X _⦋m⦌) := hX (op ⦋m⦌)
    exact hinj.countable

/-- Morphisms from `Δ[n]` into a countable simplicial set form a countable type. -/
lemma countable_hom_stdSimplex {X : SSet.{u}} (hX : IsCountableSSet X) (n : ℕ) :
    Countable ((Δ[n] : SSet.{u}) ⟶ X) := by
  have : Countable (X _⦋n⦌) := hX (op ⦋n⦌)
  exact yonedaEquiv.countable_iff.2 this

end CountableAPI

/-! ### 2. The Generating Set `K₀` for Categorical Fibrations over Quasicategories -/

section K₀Generators

/-- Index type for the generating family `K₀` of inner horn inclusions and `codiscreteBoolVert₀`. -/
inductive K₀Gen : Type where
  | horn (n : ℕ) (i : Fin (n + 3)) (h0 : 0 < i) (h1 : i < Fin.last (n + 2))
  | boolVert

namespace K₀Gen

/-- Source simplicial set of a generator in `K₀`. -/
abbrev src (g : K₀Gen) : SSet.{u} :=
  match g with
  | .horn n i _ _ => (Λ[n + 2, i] : SSet.{u})
  | .boolVert => (Δ[0] : SSet.{u})

/-- Target simplicial set of a generator in `K₀`. -/
abbrev tgt (g : K₀Gen) : SSet.{u} :=
  match g with
  | .horn n _ _ _ => (Δ[n + 2] : SSet.{u})
  | .boolVert => codiscreteBool.{u}

/-- Underlying monomorphism of a generator in `K₀`. -/
abbrev hom (g : K₀Gen) : src.{u} g ⟶ tgt.{u} g :=
  match g with
  | .horn n i _ _ => Λ[n + 2, i].ι
  | .boolVert => codiscreteBoolVert₀.{u}

instance mono_hom (g : K₀Gen) : Mono (hom.{u} g) := by
  cases g with
  | horn n i h0 h1 =>
    rw [NatTrans.mono_iff_mono_app]
    intro d; rw [mono_iff_injective]; exact Subtype.val_injective
  | boolVert =>
    rw [NatTrans.mono_iff_mono_app]
    intro d; rw [mono_iff_injective]
    intro x y _
    exact stdSimplex.ext _ _ fun _ ↦ (Fin.eq_zero _).trans (Fin.eq_zero _).symm

lemma hom_mem_joyalWeakEquivalences (g : K₀Gen) : joyalWeakEquivalences (hom.{u} g) := by
  cases g with
  | horn n i h0 h1 =>
    exact innerAnodyneExtensions_le_joyalWeakEquivalences _
      (MorphismProperty.le_llp_rlp innerHornInclusions _
        (horn_ι_mem_innerHornInclusions h0 h1))
  | boolVert => exact codiscreteBoolVert₀_mem_joyalWeakEquivalences

lemma isCountableSSet_src (g : K₀Gen) : IsCountableSSet (src.{u} g) := by
  cases g with
  | horn n i h0 h1 =>
    have : Mono (hom.{u} (.horn n i h0 h1)) := mono_hom _
    exact isCountableSSet_of_mono (hom.{u} (.horn n i h0 h1)) (isCountableSSet_stdSimplex _)
  | boolVert => exact isCountableSSet_stdSimplex 0

lemma isCountableSSet_tgt (g : K₀Gen) : IsCountableSSet (tgt.{u} g) := by
  cases g with
  | horn n _ _ _ => exact isCountableSSet_stdSimplex (n + 2)
  | boolVert => exact isCountableSSet_codiscreteBool

end K₀Gen

/-- The morphism property consisting of inner horn inclusions and `codiscreteBoolVert₀`. -/
def k0MorphismProperty : MorphismProperty SSet.{u} :=
  MorphismProperty.ofHoms K₀Gen.hom.{u}

lemma rlp_k0MorphismProperty_iff {X Y : SSet.{u}} (p : X ⟶ Y) :
    k0MorphismProperty.rlp p ↔ ∀ g : K₀Gen, HasLiftingProperty (K₀Gen.hom.{u} g) p := by
  constructor
  · intro hp g; exact hp _ (MorphismProperty.ofHoms.mk g)
  · rintro hp _ _ _ ⟨g⟩; exact hp g

/-- Over a quasicategory `Y`, a map `p : X ⟶ Y` is a categorical fibration iff it has the right
lifting property against `k0MorphismProperty`. -/
theorem categoricalFibration_iff_rlp_k0 {X Y : SSet.{u}} [Quasicategory Y] (p : X ⟶ Y) :
    CategoricalFibration p ↔ k0MorphismProperty.rlp p := by
  rw [rlp_k0MorphismProperty_iff]
  constructor
  · intro hp g
    exact hasLiftingProperty_of_mono_joyalWeakEquivalence_categoricalFibration
      (K₀Gen.hom.{u} g) (K₀Gen.hom_mem_joyalWeakEquivalences g) p
  · intro hp
    have hinner : InnerFibration p := by
      refine ⟨fun _ _ _ h ↦ ?_⟩
      obtain @⟨n, i, h0, h1⟩ := h
      exact hp (K₀Gen.horn n i h0 h1)
    have : Quasicategory X := quasicategory_of_innerFibration p
    have : HasLiftingProperty codiscreteBoolVert₀.{u} p := hp K₀Gen.boolVert
    refine ⟨fun x y e he ↦ ?_⟩
    obtain ⟨H, hH⟩ := exists_extend_codiscreteBool_of_isEquivalence e he
    have hH0 : codiscreteBoolVert₀ ≫ H = yonedaEquiv.symm (p.app (op ⦋0⦌) x) := by
      rw [← δ_one_comp_codiscreteBoolEdge, Category.assoc, hH,
        stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq]
    have hsq : CommSq (yonedaEquiv.symm x) codiscreteBoolVert₀.{u} p H := ⟨by
      rw [hH0]; apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]⟩
    let L : codiscreteBool.{u} ⟶ X := hsq.lift
    let eX : X _⦋1⦌ := yonedaEquiv (codiscreteBoolEdge ≫ L)
    have hsrc : X.δ 1 eX = x := by
      have h2 := congrArg yonedaEquiv (stdSimplex.δ_comp_yonedaEquiv_symm eX 1)
      rw [Equiv.apply_symm_apply] at h2
      dsimp only [eX] at h2 ⊢
      rw [Equiv.symm_apply_apply, ← Category.assoc, δ_one_comp_codiscreteBoolEdge, hsq.fac_left,
        Equiv.apply_symm_apply] at h2
      exact h2.symm
    let edgeX : X.Edge x (X.δ 0 eX) := Edge.mk eX hsrc rfl
    have heX : edgeX.IsEquivalence := by
      have hcbEq : (Edge.mk' codiscreteBoolEdge₁.{u}).IsEquivalence := by
        let invE : codiscreteBool.{u} _⦋1⦌ :=
          Codiscrete.equivFun.symm (fun k ↦ if k = 0 then ULift.up true else ULift.up false)
        let s₁ : codiscreteBool.{u} _⦋2⦌ :=
          Codiscrete.equivFun.symm (fun k ↦ if k = 1 then ULift.up true else ULift.up false)
        let s₂ : codiscreteBool.{u} _⦋2⦌ :=
          Codiscrete.equivFun.symm (fun k ↦ if k = 1 then ULift.up false else ULift.up true)
        have hEq {m : ℕ} {a b : codiscreteBool.{u} _⦋m⦌}
            (h : ∀ k : Fin (m + 1), Codiscrete.equivFun a k = Codiscrete.equivFun b k) :
            a = b := (Codiscrete.equivFun (X := ULift.{u} Bool) (n := m)).injective (funext h)
        refine Edge.InvStruct.isEquivalence
          { inv := Edge.mk invE (hEq fun k ↦ by fin_cases k; rfl)
              (hEq fun k ↦ by fin_cases k; rfl)
            homInvId := ⟨s₁, hEq fun k ↦ by fin_cases k <;> rfl,
              hEq fun k ↦ by fin_cases k <;> rfl, hEq fun k ↦ by fin_cases k <;> rfl⟩
            invHomId := ⟨s₂, hEq fun k ↦ by fin_cases k <;> rfl,
              hEq fun k ↦ by fin_cases k <;> rfl, hEq fun k ↦ by fin_cases k <;> rfl⟩ }
      have hmap : ((Edge.mk' codiscreteBoolEdge₁).map L).edge = edgeX.edge := by
        change L.app (op ⦋1⦌) (yonedaEquiv codiscreteBoolEdge) =
          yonedaEquiv (codiscreteBoolEdge ≫ L)
        rw [yonedaEquiv_comp]
      exact (Edge.isEquivalence_iff_of_edge_eq (e := edgeX)
        (e' := (Edge.mk' codiscreteBoolEdge₁).map L) hmap.symm).2 (hcbEq.map L)
    refine ⟨X.δ 0 eX, edgeX, heX, ?_⟩
    change p.app (op ⦋1⦌) (yonedaEquiv (codiscreteBoolEdge ≫ L)) = e.edge
    rw [← yonedaEquiv_comp, Category.assoc, hsq.fac_right, hH, Equiv.apply_symm_apply]

/-- Every monomorphism in `k0MorphismProperty.rlp.llp` is a Joyal weak equivalence. -/
theorem mono_llp_rlp_k0_le_joyalWeakEquivalences {A B : SSet.{u}} (i : A ⟶ B) [Mono i]
    (hi : k0MorphismProperty.rlp.llp i) : joyalWeakEquivalences i := by
  rw [mono_joyalWeakEquivalences_iff_llp_pre_boundary]
  intro Z _ n
  have : CategoricalFibration ((MonoidalClosed.pre ∂Δ[n].ι).app Z) :=
    categoricalFibration_pre_of_mono ∂Δ[n].ι
  exact hi _ ((categoricalFibration_iff_rlp_k0 _).1 inferInstance)

end K₀Generators

/-! ### 3. Explicit `ℕ`-Step Cell Attachment for `K₀` and Countable Subcomplex Closure -/

section ExplicitK₀Factorization

/-- Lifting problems of generators `g : K₀Gen` against a morphism `f : X ⟶ Z`. -/
structure AttachK₀Idx {X Z : SSet.{u}} (f : X ⟶ Z) where
  /-- The generator in `K₀Gen` being attached. -/
  g : K₀Gen
  /-- Top morphism `K₀Gen.src g ⟶ X` of the lifting square. -/
  top : K₀Gen.src.{u} g ⟶ X
  /-- Bottom morphism `K₀Gen.tgt g ⟶ Z` of the lifting square. -/
  bot : K₀Gen.tgt.{u} g ⟶ Z
  w : top ≫ f = K₀Gen.hom.{u} g ≫ bot

lemma k0_hom_app_injective (g : K₀Gen) (d : SimplexCategoryᵒᵖ) :
    Function.Injective ((K₀Gen.hom.{u} g).app d) :=
  (mono_iff_injective ((K₀Gen.hom.{u} g).app d)).1
    ((NatTrans.mono_iff_mono_app (K₀Gen.hom.{u} g)).1 inferInstance d)

/-- New interior cell simplices attached to `f : X ⟶ Z` in dimension `d`. -/
abbrev AttachK₀CellObj {X Z : SSet.{u}} (f : X ⟶ Z) (d : SimplexCategoryᵒᵖ) : Type u :=
  Σ (α : AttachK₀Idx f),
    { y : (K₀Gen.tgt.{u} α.g).obj d // y ∉ Set.range ((K₀Gen.hom.{u} α.g).app d) }

/-- Canonical placement of a simplex `y` of `K₀Gen.tgt α.g` into `X ⊕ AttachK₀CellObj f`. -/
noncomputable def evalAttachCell {X Z : SSet.{u}} {f : X ⟶ Z}
    (α : AttachK₀Idx f) (d : SimplexCategoryᵒᵖ) (y : (K₀Gen.tgt.{u} α.g).obj d) :
    X.obj d ⊕ AttachK₀CellObj f d := by
  classical
  exact if h : y ∈ Set.range ((K₀Gen.hom.{u} α.g).app d) then
    Sum.inl (α.top.app d (Classical.choose h))
  else
    Sum.inr (⟨α, y, h⟩ : AttachK₀CellObj f d)

lemma evalAttachCell_of_mem {X Z : SSet.{u}} {f : X ⟶ Z}
    (α : AttachK₀Idx f) (d : SimplexCategoryᵒᵖ) {y : (K₀Gen.tgt.{u} α.g).obj d}
    {a : (K₀Gen.src.{u} α.g).obj d} (ha : (K₀Gen.hom.{u} α.g).app d a = y) :
    evalAttachCell α d y = Sum.inl (α.top.app d a) := by
  classical
  unfold evalAttachCell
  have h : y ∈ Set.range ((K₀Gen.hom.{u} α.g).app d) := ⟨a, ha⟩
  split_ifs
  congr 1
  exact congrArg (α.top.app d)
    (k0_hom_app_injective α.g d ((Classical.choose_spec h).trans ha.symm))

lemma evalAttachCell_of_notMem {X Z : SSet.{u}} {f : X ⟶ Z}
    (α : AttachK₀Idx f) (d : SimplexCategoryᵒᵖ) {y : (K₀Gen.tgt.{u} α.g).obj d}
    (hy : y ∉ Set.range ((K₀Gen.hom.{u} α.g).app d)) :
    evalAttachCell α d y = Sum.inr (⟨α, y, hy⟩ : AttachK₀CellObj f d) := by
  classical
  unfold evalAttachCell
  split_ifs
  rfl

/-- One step of attaching all `K₀`-cells to `f : X ⟶ Z`. -/
noncomputable def attachK₀Step {X Z : SSet.{u}} (f : X ⟶ Z) : SSet.{u} where
  obj d := X.obj d ⊕ AttachK₀CellObj f d
  map {d₁ d₂} θ := ↾fun s ↦ match s with
    | Sum.inl x => Sum.inl (X.map θ x)
    | Sum.inr ⟨α, y, _⟩ => evalAttachCell α d₂ ((K₀Gen.tgt.{u} α.g).map θ y)
  map_id d := by
    ext s
    cases s with
    | inl x => simp
    | inr p =>
      rcases p with ⟨α, y, hy⟩
      have hy' : (K₀Gen.tgt.{u} α.g).map (𝟙 d) y ∉ Set.range ((K₀Gen.hom.{u} α.g).app d) := by
        simpa using hy
      change evalAttachCell α d ((K₀Gen.tgt.{u} α.g).map (𝟙 d) y) = Sum.inr ⟨α, y, hy⟩
      rw [evalAttachCell_of_notMem α d hy']
      exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Subtype.ext (by simp))))
  map_comp {d₁ d₂ d₃} θ₁ θ₂ := by
    ext s
    cases s with
    | inl x => simp
    | inr p =>
      rcases p with ⟨α, y, hy⟩
      have hcomp : (K₀Gen.tgt.{u} α.g).map (θ₁ ≫ θ₂) y =
          (K₀Gen.tgt.{u} α.g).map θ₂ ((K₀Gen.tgt.{u} α.g).map θ₁ y) := by
        rw [Functor.map_comp, CategoryTheory.comp_apply]
      change evalAttachCell α d₃ ((K₀Gen.tgt.{u} α.g).map (θ₁ ≫ θ₂) y) =
        (match evalAttachCell α d₂ ((K₀Gen.tgt.{u} α.g).map θ₁ y) with
        | Sum.inl x => Sum.inl (X.map θ₂ x)
        | Sum.inr ⟨α', y', _⟩ => evalAttachCell α' d₃ ((K₀Gen.tgt.{u} α'.g).map θ₂ y'))
      by_cases h₁ : (K₀Gen.tgt.{u} α.g).map θ₁ y ∈ Set.range ((K₀Gen.hom.{u} α.g).app d₂)
      · rcases h₁ with ⟨a, ha⟩
        rw [evalAttachCell_of_mem α d₂ ha]
        have ha₂ : (K₀Gen.hom.{u} α.g).app d₃ ((K₀Gen.src.{u} α.g).map θ₂ a) =
            (K₀Gen.tgt.{u} α.g).map (θ₁ ≫ θ₂) y := by
          rw [NatTrans.naturality_apply (K₀Gen.hom.{u} α.g), ha, hcomp]
        rw [evalAttachCell_of_mem α d₃ ha₂]
        exact congrArg Sum.inl (NatTrans.naturality_apply α.top θ₂ a)
      · rw [evalAttachCell_of_notMem α d₂ h₁, hcomp]

/-- Canonical inclusion `X ⟶ attachK₀Step f`. -/
noncomputable def attachK₀Incl {X Z : SSet.{u}} (f : X ⟶ Z) :
    X ⟶ attachK₀Step f where
  app _ := ↾Sum.inl
  naturality _ _ _ := by ext x; rfl

lemma mono_attachK₀Incl {X Z : SSet.{u}} (f : X ⟶ Z) : Mono (attachK₀Incl f) := by
  rw [NatTrans.mono_iff_mono_app]
  intro d; rw [mono_iff_injective]; exact Sum.inl_injective

/-- Canonical projection `attachK₀Step f ⟶ Z`. -/
noncomputable def attachK₀Proj {X Z : SSet.{u}} (f : X ⟶ Z) :
    attachK₀Step f ⟶ Z where
  app d := ↾fun s ↦ match s with
    | Sum.inl x => f.app d x
    | Sum.inr ⟨α, y, _⟩ => α.bot.app d y
  naturality d₁ d₂ θ := by
    ext s
    cases s with
    | inl x => exact NatTrans.naturality_apply f θ x
    | inr p =>
      rcases p with ⟨α, y, hy⟩
      change (match evalAttachCell α d₂ ((K₀Gen.tgt.{u} α.g).map θ y) with
        | Sum.inl x => f.app d₂ x
        | Sum.inr ⟨α', y', _⟩ => α'.bot.app d₂ y') = Z.map θ (α.bot.app d₁ y)
      by_cases h : (K₀Gen.tgt.{u} α.g).map θ y ∈ Set.range ((K₀Gen.hom.{u} α.g).app d₂)
      · rcases h with ⟨a, ha⟩
        rw [evalAttachCell_of_mem α d₂ ha]
        dsimp only
        have h1 : f.app d₂ (α.top.app d₂ a) = α.bot.app d₂ ((K₀Gen.hom.{u} α.g).app d₂ a) :=
          congrArg (fun φ : K₀Gen.src.{u} α.g ⟶ Z ↦ φ.app d₂ a) α.w
        rw [h1, ha]
        exact NatTrans.naturality_apply α.bot θ y
      · rw [evalAttachCell_of_notMem α d₂ h]
        exact NatTrans.naturality_apply α.bot θ y

private lemma attachK₀Incl_proj {X Z : SSet.{u}} (f : X ⟶ Z) :
    attachK₀Incl f ≫ attachK₀Proj f = f := by
  apply NatTrans.ext; funext d; ext x; rfl

/-- The attached cell `K₀Gen.tgt α.g ⟶ attachK₀Step f` solving the lifting problem `α`. -/
noncomputable def attachK₀Cell {X Z : SSet.{u}} {f : X ⟶ Z} (α : AttachK₀Idx f) :
    K₀Gen.tgt.{u} α.g ⟶ attachK₀Step f where
  app d := ↾fun y ↦ evalAttachCell α d y
  naturality d₁ d₂ θ := by
    ext y
    change evalAttachCell α d₂ ((K₀Gen.tgt.{u} α.g).map θ y) =
      (match evalAttachCell α d₁ y with
      | Sum.inl x => Sum.inl (X.map θ x)
      | Sum.inr ⟨α', y', _⟩ => evalAttachCell α' d₂ ((K₀Gen.tgt.{u} α'.g).map θ y'))
    by_cases h₁ : y ∈ Set.range ((K₀Gen.hom.{u} α.g).app d₁)
    · rcases h₁ with ⟨a, ha⟩
      rw [evalAttachCell_of_mem α d₁ ha]
      have ha₂ : (K₀Gen.hom.{u} α.g).app d₂ ((K₀Gen.src.{u} α.g).map θ a) =
          (K₀Gen.tgt.{u} α.g).map θ y := by
        rw [NatTrans.naturality_apply (K₀Gen.hom.{u} α.g), ha]
      rw [evalAttachCell_of_mem α d₂ ha₂]
      exact congrArg Sum.inl (NatTrans.naturality_apply α.top θ a)
    · rw [evalAttachCell_of_notMem α d₁ h₁]

@[simp]
lemma hom_comp_attachK₀Cell {X Z : SSet.{u}} {f : X ⟶ Z} (α : AttachK₀Idx f) :
    K₀Gen.hom.{u} α.g ≫ attachK₀Cell α = α.top ≫ attachK₀Incl f := by
  apply NatTrans.ext; funext d; ext a
  exact evalAttachCell_of_mem α d rfl

@[simp]
lemma attachK₀Cell_comp_proj {X Z : SSet.{u}} {f : X ⟶ Z} (α : AttachK₀Idx f) :
    attachK₀Cell α ≫ attachK₀Proj f = α.bot := by
  apply NatTrans.ext; funext d; ext y
  change (match evalAttachCell α d y with
    | Sum.inl x => f.app d x
    | Sum.inr ⟨α', y', _⟩ => α'.bot.app d y') = α.bot.app d y
  by_cases h : y ∈ Set.range ((K₀Gen.hom.{u} α.g).app d)
  · rcases h with ⟨a, ha⟩
    rw [evalAttachCell_of_mem α d ha]
    dsimp only
    have h1 : f.app d (α.top.app d a) = α.bot.app d ((K₀Gen.hom.{u} α.g).app d a) :=
      congrArg (fun φ : K₀Gen.src.{u} α.g ⟶ Z ↦ φ.app d a) α.w
    rw [h1, ha]
  · rw [evalAttachCell_of_notMem α d h]

/-- Subcomplex of `attachK₀Step f` built from a subcomplex `S ≤ X` and a subset `J` of cells
whose attaching boundaries land in `S`. -/
def attachK₀Sub {X Z : SSet.{u}} {f : X ⟶ Z} (S : X.Subcomplex)
    (J : Set (AttachK₀Idx f))
    (hJ : ∀ α ∈ J, ∀ d a, α.top.app d a ∈ S.obj d) :
    (attachK₀Step f).Subcomplex where
  obj d := { s | match s with
    | Sum.inl x => x ∈ S.obj d
    | Sum.inr ⟨α, _, _⟩ => α ∈ J }
  map {d₁ d₂} θ := by
    rintro s hs
    cases s with
    | inl x => exact S.map θ hs
    | inr p =>
      rcases p with ⟨α, y, hy⟩
      change (match evalAttachCell α d₂ ((K₀Gen.tgt.{u} α.g).map θ y) with
        | Sum.inl x => x ∈ S.obj d₂
        | Sum.inr ⟨α', _, _⟩ => α' ∈ J)
      by_cases h : (K₀Gen.tgt.{u} α.g).map θ y ∈ Set.range ((K₀Gen.hom.{u} α.g).app d₂)
      · rcases h with ⟨a, ha⟩
        rw [evalAttachCell_of_mem α d₂ ha]
        exact hJ α hs d₂ a
      · rw [evalAttachCell_of_notMem α d₂ h]
        exact hs

/-- The inclusion `S ↪ attachK₀Sub S J` lifts against every morphism in `k0MorphismProperty.rlp`. -/
lemma hasLiftingProperty_attachK₀Sub {X Z : SSet.{u}} {f : X ⟶ Z}
    (S : X.Subcomplex) (J : Set (AttachK₀Idx f))
    (hJ : ∀ α ∈ J, ∀ d a, α.top.app d a ∈ S.obj d)
    {U V : SSet.{u}} (p : U ⟶ V) (hp : k0MorphismProperty.rlp p) :
    HasLiftingProperty
      (Subcomplex.lift (S.ι ≫ attachK₀Incl f) (by rintro d _ ⟨⟨x₀, hx₀⟩, rfl⟩; exact hx₀) :
        (S : SSet.{u}) ⟶ (attachK₀Sub S J hJ : SSet.{u}))
      p := by
  let iSJ : (S : SSet.{u}) ⟶ (attachK₀Sub S J hJ : SSet.{u}) :=
    Subcomplex.lift (S.ι ≫ attachK₀Incl f) (by rintro d _ ⟨⟨x₀, hx₀⟩, rfl⟩; exact hx₀)
  refine ⟨fun {t b} sq ↦ ?_⟩
  classical
  have htopMem (α : AttachK₀Idx f) (hα : α ∈ J) : Subcomplex.range α.top ≤ S := by
    rintro d _ ⟨a, rfl⟩; exact hJ α hα d a
  have hcellMem (α : AttachK₀Idx f) (hα : α ∈ J) :
      Subcomplex.range (attachK₀Cell α) ≤ attachK₀Sub S J hJ := by
    rintro d _ ⟨y, rfl⟩
    change (match evalAttachCell α d y with
      | Sum.inl x => x ∈ S.obj d
      | Sum.inr ⟨α', _, _⟩ => α' ∈ J)
    by_cases h : y ∈ Set.range ((K₀Gen.hom.{u} α.g).app d)
    · rcases h with ⟨a, ha⟩
      rw [evalAttachCell_of_mem α d ha]; exact hJ α hα d a
    · rw [evalAttachCell_of_notMem α d h]; exact hα
  have hlift (α : AttachK₀Idx f) (hα : α ∈ J) :
      ∃ l : K₀Gen.tgt.{u} α.g ⟶ U,
        K₀Gen.hom.{u} α.g ≫ l = Subcomplex.lift α.top (htopMem α hα) ≫ t ∧
        l ≫ p = Subcomplex.lift (attachK₀Cell α) (hcellMem α hα) ≫ b := by
    have : HasLiftingProperty (K₀Gen.hom.{u} α.g) p :=
      (rlp_k0MorphismProperty_iff p).1 hp α.g
    let tα : K₀Gen.src.{u} α.g ⟶ U := Subcomplex.lift α.top (htopMem α hα) ≫ t
    let cα : K₀Gen.tgt.{u} α.g ⟶ (attachK₀Sub S J hJ : SSet.{u}) :=
      Subcomplex.lift (attachK₀Cell α) (hcellMem α hα)
    have hsqα : CommSq tα (K₀Gen.hom.{u} α.g) p (cα ≫ b) := ⟨by
      dsimp only [tα, cα]
      rw [Category.assoc, sq.w, ← Category.assoc, ← Category.assoc]
      congr 1
      rw [← cancel_mono (attachK₀Sub S J hJ).ι, Category.assoc, Category.assoc,
        Subcomplex.lift_ι, Subcomplex.lift_ι, ← Category.assoc, Subcomplex.lift_ι]
      exact (hom_comp_attachK₀Cell α).symm⟩
    exact ⟨hsqα.lift, hsqα.fac_left, hsqα.fac_right⟩
  let lChoice (α : AttachK₀Idx f) (hα : α ∈ J) : K₀Gen.tgt.{u} α.g ⟶ U :=
    Classical.choose (hlift α hα)
  have hl_left (α : AttachK₀Idx f) (hα : α ∈ J) :
      K₀Gen.hom.{u} α.g ≫ lChoice α hα = Subcomplex.lift α.top (htopMem α hα) ≫ t :=
    (Classical.choose_spec (hlift α hα)).1
  have hl_right (α : AttachK₀Idx f) (hα : α ∈ J) :
      lChoice α hα ≫ p = Subcomplex.lift (attachK₀Cell α) (hcellMem α hα) ≫ b :=
    (Classical.choose_spec (hlift α hα)).2
  let L : (attachK₀Sub S J hJ : SSet.{u}) ⟶ U :=
    { app := fun d ↦ ↾fun s ↦ match s with
        | ⟨Sum.inl x, hx⟩ => t.app d ⟨x, hx⟩
        | ⟨Sum.inr ⟨α, y, _⟩, hα⟩ => (lChoice α hα).app d y
      naturality := fun d₁ d₂ θ ↦ by
        ext s
        rcases s with ⟨s, hs⟩
        cases s with
        | inl x => exact NatTrans.naturality_apply t θ ⟨x, hs⟩
        | inr q =>
          rcases q with ⟨α, y, hy⟩
          change (match ((attachK₀Sub S J hJ : SSet.{u}).map θ ⟨Sum.inr ⟨α, y, hy⟩, hs⟩) with
            | ⟨Sum.inl x, hx⟩ => t.app d₂ ⟨x, hx⟩
            | ⟨Sum.inr ⟨α', y', _⟩, hα'⟩ => (lChoice α' hα').app d₂ y') =
            U.map θ ((lChoice α hs).app d₁ y)
          by_cases h : (K₀Gen.tgt.{u} α.g).map θ y ∈ Set.range ((K₀Gen.hom.{u} α.g).app d₂)
          · rcases h with ⟨a, ha⟩
            have hSub : ((attachK₀Sub S J hJ : SSet.{u}).map θ ⟨Sum.inr ⟨α, y, hy⟩, hs⟩) =
                ⟨Sum.inl (α.top.app d₂ a), hJ α hs d₂ a⟩ :=
              Subtype.ext (evalAttachCell_of_mem α d₂ ha)
            rw [hSub]
            change t.app d₂ ⟨α.top.app d₂ a, hJ α hs d₂ a⟩ = U.map θ ((lChoice α hs).app d₁ y)
            have h2 : (lChoice α hs).app d₂ ((K₀Gen.hom.{u} α.g).app d₂ a) =
                t.app d₂ ⟨α.top.app d₂ a, hJ α hs d₂ a⟩ :=
              congrArg (fun φ : K₀Gen.src.{u} α.g ⟶ U ↦ φ.app d₂ a) (hl_left α hs)
            rw [← h2, ha]
            exact NatTrans.naturality_apply (lChoice α hs) θ y
          · have hSub : ((attachK₀Sub S J hJ : SSet.{u}).map θ ⟨Sum.inr ⟨α, y, hy⟩, hs⟩) =
                ⟨Sum.inr ⟨α, (K₀Gen.tgt.{u} α.g).map θ y, h⟩, hs⟩ :=
              Subtype.ext (evalAttachCell_of_notMem α d₂ h)
            rw [hSub]
            exact NatTrans.naturality_apply (lChoice α hs) θ y }
  refine ⟨⟨{ l := L, fac_left := ?_, fac_right := ?_ }⟩⟩
  · apply NatTrans.ext; funext d; ext x; rfl
  · apply NatTrans.ext; funext d; ext s
    rcases s with ⟨s, hs⟩
    cases s with
    | inl x =>
      exact congrArg (fun φ : (S : SSet.{u}) ⟶ V ↦ φ.app d ⟨x, hs⟩) sq.w
    | inr q =>
      rcases q with ⟨α, y, hy⟩
      have h1 : p.app d ((lChoice α hs).app d y) =
          b.app d ⟨(attachK₀Cell α).app d y, hcellMem α hs d ⟨y, rfl⟩⟩ :=
        congrArg (fun φ : K₀Gen.tgt.{u} α.g ⟶ V ↦ φ.app d y) (hl_right α hs)
      have hsub : (⟨(attachK₀Cell α).app d y, hcellMem α hs d ⟨y, rfl⟩⟩ :
          (attachK₀Sub S J hJ).obj d) = ⟨Sum.inr ⟨α, y, hy⟩, hs⟩ :=
        Subtype.ext (evalAttachCell_of_notMem α d hy)
      rw [hsub] at h1
      exact h1

/-- Data of the `ℕ`-step chain `Y 0 = X ↪ Y 1 ↪ Y 2 ↪ ...` over `Z`. -/
noncomputable def k0ChainObj {X Z : SSet.{u}} (f : X ⟶ Z) (k : ℕ) :
    Σ (Y : SSet.{u}), (Y ⟶ Z) :=
  match k with
  | 0 => ⟨X, f⟩
  | k + 1 => ⟨attachK₀Step (k0ChainObj f k).2, attachK₀Proj (k0ChainObj f k).2⟩

/-- One-step inclusion `(k0ChainObj f k).1 ⟶ (k0ChainObj f (k + 1)).1`. -/
noncomputable def k0ChainIncl {X Z : SSet.{u}} (f : X ⟶ Z) (k : ℕ) :
    (k0ChainObj f k).1 ⟶ (k0ChainObj f (k + 1)).1 :=
  attachK₀Incl (k0ChainObj f k).2

lemma mono_k0ChainIncl {X Z : SSet.{u}} (f : X ⟶ Z) (k : ℕ) : Mono (k0ChainIncl f k) :=
  mono_attachK₀Incl (k0ChainObj f k).2

@[simp]
lemma k0ChainIncl_proj {X Z : SSet.{u}} (f : X ⟶ Z) (k : ℕ) :
    k0ChainIncl f k ≫ (k0ChainObj f (k + 1)).2 = (k0ChainObj f k).2 :=
  attachK₀Incl_proj (k0ChainObj f k).2

/-- Transition map `Y k₁ ⟶ Y k₂` for `k₁ ≤ k₂`. -/
noncomputable def k0ChainTrans {X Z : SSet.{u}} (f : X ⟶ Z)
    {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) : (k0ChainObj f k₁).1 ⟶ (k0ChainObj f k₂).1 :=
  if heq : k₁ = k₂ then
    eqToHom (by rw [heq])
  else
    k0ChainTrans f (Nat.le_pred_of_lt (Nat.lt_of_le_of_ne h heq)) ≫
      k0ChainIncl f (k₂ - 1) ≫
      eqToHom (by
        have hk : k₂ - 1 + 1 = k₂ := Nat.sub_add_cancel (by omega)
        exact congrArg (fun m ↦ (k0ChainObj f m).1) hk)

@[simp]
lemma k0ChainTrans_refl {X Z : SSet.{u}} (f : X ⟶ Z) (k : ℕ) :
    k0ChainTrans f (le_refl k) = 𝟙 _ := by
  unfold k0ChainTrans
  split_ifs with heq
  · rfl
  · exact False.elim (heq rfl)

lemma k0ChainTrans_succ {X Z : SSet.{u}} (f : X ⟶ Z) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    k0ChainTrans f (Nat.le_succ_of_le h) =
      k0ChainTrans f h ≫ k0ChainIncl f k₂ := by
  conv_lhs => unfold k0ChainTrans
  split_ifs with heq
  · omega
  · change k0ChainTrans f h ≫ k0ChainIncl f k₂ ≫ eqToHom rfl = _
    simp

lemma k0ChainTrans_comp {X Z : SSet.{u}} (f : X ⟶ Z) {k₁ k₂ k₃ : ℕ}
    (h₁ : k₁ ≤ k₂) (h₂ : k₂ ≤ k₃) :
    k0ChainTrans f h₁ ≫ k0ChainTrans f h₂ = k0ChainTrans f (h₁.trans h₂) := by
  induction k₃ with
  | zero =>
    have h20 : k₂ = 0 := by omega
    subst h20; rw [k0ChainTrans_refl, Category.comp_id]
  | succ m ih =>
    by_cases hkm : k₂ = m + 1
    · subst hkm; rw [k0ChainTrans_refl, Category.comp_id]
    · have h₂' : k₂ ≤ m := by omega
      rw [k0ChainTrans_succ f h₂', k0ChainTrans_succ f (h₁.trans h₂'), ← Category.assoc, ih h₂']

lemma k0ChainTrans_proj {X Z : SSet.{u}} (f : X ⟶ Z) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    k0ChainTrans f h ≫ (k0ChainObj f k₂).2 = (k0ChainObj f k₁).2 := by
  induction k₂ with
  | zero =>
    have h10 : k₁ = 0 := by omega
    subst h10; rw [k0ChainTrans_refl, Category.id_comp]
  | succ m ih =>
    by_cases hkm : k₁ = m + 1
    · subst hkm; rw [k0ChainTrans_refl, Category.id_comp]
    · have h' : k₁ ≤ m := by omega
      rw [k0ChainTrans_succ f h', Category.assoc, k0ChainIncl_proj, ih h']

lemma mono_k0ChainTrans {X Z : SSet.{u}} (f : X ⟶ Z) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    Mono (k0ChainTrans f h) := by
  induction k₂ with
  | zero =>
    have h10 : k₁ = 0 := by omega
    subst h10; rw [k0ChainTrans_refl]; infer_instance
  | succ m ih =>
    by_cases hkm : k₁ = m + 1
    · subst hkm; rw [k0ChainTrans_refl]; infer_instance
    · have h' : k₁ ≤ m := by omega
      rw [k0ChainTrans_succ f h']
      have : Mono (k0ChainTrans f h') := ih h'
      have : Mono (k0ChainIncl f m) := mono_k0ChainIncl f m
      exact mono_comp (k0ChainTrans f h') (k0ChainIncl f m)

lemma k0ChainTrans_app_injective {X Z : SSet.{u}} (f : X ⟶ Z) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂)
    (d : SimplexCategoryᵒᵖ) : Function.Injective ((k0ChainTrans f h).app d) := by
  have : Mono (k0ChainTrans f h) := mono_k0ChainTrans f h
  exact (mono_iff_injective ((k0ChainTrans f h).app d)).1
    ((NatTrans.mono_iff_mono_app (k0ChainTrans f h)).1 inferInstance d)

/-- Equivalence relation identifying simplices across the `ℕ`-chain `k0ChainObj f`. -/
def k0ColimSetoid {X Z : SSet.{u}} (f : X ⟶ Z) (d : SimplexCategoryᵒᵖ) :
    Setoid (Σ k : ℕ, (k0ChainObj f k).1.obj d) where
  r p q := ∃ (m : ℕ) (h₁ : p.1 ≤ m) (h₂ : q.1 ≤ m),
    (k0ChainTrans f h₁).app d p.2 = (k0ChainTrans f h₂).app d q.2
  iseqv :=
    { refl := fun p ↦ ⟨p.1, le_refl _, le_refl _, rfl⟩
      symm := fun ⟨m, h₁, h₂, h⟩ ↦ ⟨m, h₂, h₁, h.symm⟩
      trans := fun {p q r} ⟨m₁, hp₁, hq₁, h₁⟩ ⟨m₂, hq₂, hr₂, h₂⟩ ↦ by
        let m := max m₁ m₂
        have hm₁ : m₁ ≤ m := le_max_left _ _
        have hm₂ : m₂ ≤ m := le_max_right _ _
        refine ⟨m, hp₁.trans hm₁, hr₂.trans hm₂, ?_⟩
        rw [← k0ChainTrans_comp f hp₁ hm₁, ← k0ChainTrans_comp f hr₂ hm₂]
        change (k0ChainTrans f hm₁).app d ((k0ChainTrans f hp₁).app d p.2) =
          (k0ChainTrans f hm₂).app d ((k0ChainTrans f hr₂).app d r.2)
        rw [h₁, ← h₂]
        change (k0ChainTrans f hq₁ ≫ k0ChainTrans f hm₁).app d q.2 =
          (k0ChainTrans f hq₂ ≫ k0ChainTrans f hm₂).app d q.2
        rw [k0ChainTrans_comp, k0ChainTrans_comp] }

/-- Explicit sequential colimit `K₀Colim f` of the `ℕ`-chain `k0ChainObj f`. -/
noncomputable def k0Colim {X Z : SSet.{u}} (f : X ⟶ Z) : SSet.{u} where
  obj d := Quotient (k0ColimSetoid f d)
  map {d₁ d₂} θ := ↾Quotient.map (fun p ↦ ⟨p.1, (k0ChainObj f p.1).1.map θ p.2⟩) (by
    rintro ⟨k₁, x₁⟩ ⟨k₂, x₂⟩ ⟨m, h₁, h₂, h⟩
    refine ⟨m, h₁, h₂, ?_⟩
    change (k0ChainTrans f h₁).app d₂ ((k0ChainObj f k₁).1.map θ x₁) =
      (k0ChainTrans f h₂).app d₂ ((k0ChainObj f k₂).1.map θ x₂)
    rw [NatTrans.naturality_apply (k0ChainTrans f h₁),
      NatTrans.naturality_apply (k0ChainTrans f h₂), h])
  map_id d := by
    ext q; refine Quotient.inductionOn q fun ⟨k, x⟩ ↦ ?_
    change Quotient.mk (k0ColimSetoid f d) ⟨k, (k0ChainObj f k).1.map (𝟙 d) x⟩ = _
    simp
  map_comp {d₁ d₂ d₃} θ₁ θ₂ := by
    ext q; refine Quotient.inductionOn q fun ⟨k, x⟩ ↦ ?_
    change Quotient.mk (k0ColimSetoid f d₃) ⟨k, (k0ChainObj f k).1.map (θ₁ ≫ θ₂) x⟩ =
      Quotient.mk (k0ColimSetoid f d₃) ⟨k, (k0ChainObj f k).1.map θ₂ ((k0ChainObj f k).1.map θ₁ x)⟩
    simp

/-- Canonical stage inclusion `Y k ⟶ k0Colim f`. -/
noncomputable def k0ColimIncl {X Z : SSet.{u}} (f : X ⟶ Z) (k : ℕ) :
    (k0ChainObj f k).1 ⟶ k0Colim f where
  app d := ↾fun x ↦ Quotient.mk (k0ColimSetoid f d) ⟨k, x⟩
  naturality _ _ _ := by ext x; rfl

lemma k0ChainTrans_comp_colimIncl {X Z : SSet.{u}} (f : X ⟶ Z) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    k0ChainTrans f h ≫ k0ColimIncl f k₂ = k0ColimIncl f k₁ := by
  apply NatTrans.ext; funext d; ext x
  apply Quotient.sound
  exact ⟨k₂, le_refl k₂, h, by rw [k0ChainTrans_refl]; rfl⟩

lemma k0ColimIncl_app_injective {X Z : SSet.{u}} (f : X ⟶ Z) (k : ℕ)
    (d : SimplexCategoryᵒᵖ) : Function.Injective ((k0ColimIncl f k).app d) := by
  intro x₁ x₂ h
  obtain ⟨m, h₁, h₂, hm⟩ := Quotient.exact h
  exact k0ChainTrans_app_injective f h₁ d hm

lemma mono_k0ColimIncl {X Z : SSet.{u}} (f : X ⟶ Z) (k : ℕ) :
    Mono (k0ColimIncl f k) := by
  rw [NatTrans.mono_iff_mono_app]
  intro d; rw [mono_iff_injective]; exact k0ColimIncl_app_injective f k d

/-- Canonical projection `k0Colim f ⟶ Z`. -/
noncomputable def k0ColimProj {X Z : SSet.{u}} (f : X ⟶ Z) :
    k0Colim f ⟶ Z where
  app d := ↾Quotient.lift (fun p : Σ k : ℕ, (k0ChainObj f k).1.obj d ↦
      (k0ChainObj f p.1).2.app d p.2) (by
    rintro ⟨k₁, x₁⟩ ⟨k₂, x₂⟩ ⟨m, h₁, h₂, h⟩
    have hp₁ : (k0ChainObj f m).2.app d ((k0ChainTrans f h₁).app d x₁) =
        (k0ChainObj f k₁).2.app d x₁ :=
      congrArg (fun φ : (k0ChainObj f k₁).1 ⟶ Z ↦ φ.app d x₁) (k0ChainTrans_proj f h₁)
    have hp₂ : (k0ChainObj f m).2.app d ((k0ChainTrans f h₂).app d x₂) =
        (k0ChainObj f k₂).2.app d x₂ :=
      congrArg (fun φ : (k0ChainObj f k₂).1 ⟶ Z ↦ φ.app d x₂) (k0ChainTrans_proj f h₂)
    rw [← hp₁, ← hp₂, h])
  naturality d₁ d₂ θ := by
    ext q; refine Quotient.inductionOn q fun ⟨k, x⟩ ↦ ?_
    exact NatTrans.naturality_apply (k0ChainObj f k).2 θ x

@[simp]
lemma k0ColimIncl_comp_proj {X Z : SSet.{u}} (f : X ⟶ Z) (k : ℕ) :
    k0ColimIncl f k ≫ k0ColimProj f = (k0ChainObj f k).2 := by
  apply NatTrans.ext; funext d; ext x; rfl

/-- Every morphism `K₀Gen.src g ⟶ k0Colim f` factors through some finite stage `k0ChainObj f k`. -/
private lemma k0Gen_src_factors_stage {X Z : SSet.{u}} (f : X ⟶ Z) (g : K₀Gen)
    (t : K₀Gen.src.{u} g ⟶ k0Colim f) :
    ∃ (k : ℕ) (t' : K₀Gen.src.{u} g ⟶ (k0ChainObj f k).1), t' ≫ k0ColimIncl f k = t := by
  classical
  cases g with
  | boolVert =>
    let v : (k0Colim f) _⦋0⦌ := yonedaEquiv t
    obtain ⟨⟨k, x⟩, hx⟩ := Quotient.exists_rep v
    refine ⟨k, yonedaEquiv.symm x, ?_⟩
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact hx
  | horn n i h0 h1 =>
    have hrep (j : Fin (n + 3)) (hji : j ≠ i) :
        ∃ (k : ℕ) (x : (k0ChainObj f k).1 _⦋n + 1⦌),
          (k0ColimIncl f k).app (op ⦋n + 1⦌) x = t.app (op ⦋n + 1⦌) (hornFace hji) := by
      obtain ⟨⟨k, x⟩, hx⟩ := Quotient.exists_rep (t.app (op ⦋n + 1⦌) (hornFace hji))
      exact ⟨k, x, hx⟩
    let kFun : Fin (n + 3) → ℕ := fun j ↦
      if hji : j ≠ i then Classical.choose (hrep j hji) else 0
    let k : ℕ := Finset.univ.sup kFun
    have hmem (d : SimplexCategoryᵒᵖ) (s : (Λ[n + 2, i] : SSet.{u}).obj d) :
        ∃ x : (k0ChainObj f k).1.obj d, (k0ColimIncl f k).app d x = t.app d s := by
      obtain ⟨j, hji, ψ, rfl⟩ := horn_simplex_eq_map_face s
      let kj := Classical.choose (hrep j hji)
      let xj := Classical.choose (Classical.choose_spec (hrep j hji))
      have hxj : (k0ColimIncl f kj).app (op ⦋n + 1⦌) xj =
          t.app (op ⦋n + 1⦌) (hornFace hji) :=
        Classical.choose_spec (Classical.choose_spec (hrep j hji))
      have hle : kj ≤ k := by
        have h1 : kFun j ≤ k := Finset.le_sup (Finset.mem_univ j)
        have h2 : kFun j = kj := by
          dsimp only [kFun]; split_ifs; rfl
        omega
      refine ⟨(k0ChainObj f k).1.map ψ ((k0ChainTrans f hle).app (op ⦋n + 1⦌) xj), ?_⟩
      rw [NatTrans.naturality_apply (k0ColimIncl f k)]
      have h2 : (k0ColimIncl f k).app (op ⦋n + 1⦌) ((k0ChainTrans f hle).app (op ⦋n + 1⦌) xj) =
          (k0ColimIncl f kj).app (op ⦋n + 1⦌) xj :=
        congrArg (fun φ : (k0ChainObj f kj).1 ⟶ k0Colim f ↦ φ.app (op ⦋n + 1⦌) xj)
          (k0ChainTrans_comp_colimIncl f hle)
      rw [h2, hxj, ← NatTrans.naturality_apply t]
    let t' : (Λ[n + 2, i] : SSet.{u}) ⟶ (k0ChainObj f k).1 :=
      { app := fun d ↦ ↾fun s ↦ Classical.choose (hmem d s)
        naturality := fun d₁ d₂ θ ↦ by
          ext s
          apply k0ColimIncl_app_injective f k d₂
          change (k0ColimIncl f k).app d₂
              (Classical.choose (hmem d₂ ((Λ[n + 2, i] : SSet.{u}).map θ s))) =
            (k0ColimIncl f k).app d₂
              ((k0ChainObj f k).1.map θ (Classical.choose (hmem d₁ s)))
          rw [Classical.choose_spec (hmem d₂ _), NatTrans.naturality_apply (k0ColimIncl f k),
            Classical.choose_spec (hmem d₁ s), NatTrans.naturality_apply t] }
    refine ⟨k, t', ?_⟩
    apply NatTrans.ext; funext d; ext s
    exact Classical.choose_spec (hmem d s)

/-- The projection `k0ColimProj f : k0Colim f ⟶ Z` has the right lifting property against `K₀`. -/
lemma k0ColimProj_mem_rlp_k0 {X Z : SSet.{u}} (f : X ⟶ Z) :
    k0MorphismProperty.rlp (k0ColimProj f) := by
  rw [rlp_k0MorphismProperty_iff]
  intro g
  refine ⟨fun {t b} sq ↦ ?_⟩
  obtain ⟨k, t', ht'⟩ := k0Gen_src_factors_stage f g t
  let α : AttachK₀Idx (k0ChainObj f k).2 :=
    { g := g, top := t', bot := b,
      w := by rw [← k0ColimIncl_comp_proj f k, ← Category.assoc, ht', sq.w] }
  let inclNext : attachK₀Step (k0ChainObj f k).2 ⟶ k0Colim f := k0ColimIncl f (k + 1)
  let l : K₀Gen.tgt.{u} g ⟶ k0Colim f := attachK₀Cell α ≫ inclNext
  refine ⟨⟨{ l := l, fac_left := ?_, fac_right := ?_ }⟩⟩
  · dsimp only [l]
    rw [← Category.assoc, hom_comp_attachK₀Cell α, Category.assoc]
    have hstep : attachK₀Incl (k0ChainObj f k).2 ≫ inclNext = k0ColimIncl f k := by
      have h1 := k0ChainTrans_comp_colimIncl f (Nat.le_succ k)
      rw [k0ChainTrans_succ f (le_refl k), k0ChainTrans_refl, Category.id_comp] at h1
      exact h1
    rw [hstep]; exact ht'
  · dsimp only [l]
    rw [Category.assoc]
    have hproj : inclNext ≫ k0ColimProj f = attachK₀Proj (k0ChainObj f k).2 :=
      k0ColimIncl_comp_proj f (k + 1)
    rw [hproj]; exact attachK₀Cell_comp_proj α

end ExplicitK₀Factorization

end SSet
