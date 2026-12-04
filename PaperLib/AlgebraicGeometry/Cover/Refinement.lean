module

public import Mathlib.AlgebraicGeometry.Cover.QuasiCompact

/-!
# Refinements, Global Sections, and Unconditional Sheaf Descent for Pre-`0`-Hypercovers

This module develops the refinement preorder, split-family characterizations, pullback
functoriality, unconditional presheaf amalgamation, and principal affine open-cover section
criteria for indexed families of morphisms (`CategoryTheory.PreZeroHypercover`):

- **Refinement morphisms and preorder (`PreZeroHypercover.Refines`)**: an indexed family `𝒰` over
  `S` refines `𝒱` when `Nonempty (𝒰.Hom 𝒱)` holds across arbitrary index universes. Refinement is
  reflexive, transitive, invariant under isomorphism, bijective reindexing, and deduplication
  (`shrink`), monotone on generated sieves (`sieve₀`), and functorial under functors (`map`) and
  base change (`Hom.pullback₁`, `Refines.pullback₁`, `Refines.pullback₂`). Disjoint sums (`sum`)
  furnish binary joins, pairwise fiber products (`inter`) furnish binary meets when pullbacks
  exist, `empty S` is the bottom element, and `singleton (𝟙 S)` is the top element. On schemes,
  quasi-compactness transfers forward along refinements
  (`AlgebraicGeometry.QuasiCompactCover.of_refines`).
- **Global sections and split families (`PreZeroHypercover.HasSection`)**: an indexed family `𝒰`
  over `S` admits a global section when `s ≫ 𝒰.f i = 𝟙 S` for some `i : 𝒰.I₀` and `s : S ⟶ 𝒰.X i`
  (equivalently, some leg `𝒰.f i` is a split epimorphism). This is equivalent both to
  `(singleton (𝟙 S)).Refines 𝒰` and to `𝒰.sieve₀ = ⊤` (`hasSection_tfae`). Pulling back any family
  `𝒰` along one of its own legs `𝒰.f i` universally splits via `pullback.diagonal (𝒰.f i)`
  (`hasSection_pullback₁_self`), and `𝒰.Refines 𝒱` holds if and only if `𝒱.pullback₁ (𝒰.f i)`
  admits a global section for every `i : 𝒰.I₀` (`refines_iff_forall_hasSection_pullback₁`).
- **Unconditional presheaf separation and sheaf descent**: without any pullback or Grothendieck
  topology hypotheses on `C`, any split family `𝒰` satisfies both `𝒰.presieve₀.IsSeparatedFor P`
  and `𝒰.presieve₀.IsSheafFor P` for every `Type*`-valued presheaf `P` (with explicit amalgamation
  formula `P.map h.sectionHom.op (x (𝒰.f h.idx) _)`), and hence objectwise for category-valued
  presheaves via `coyoneda`.
- **Principal affine open covers and polynomial witnesses**: on `Spec R`, the principal affine open
  cover `Scheme.affineOpenCoverOfSpanRangeEqTop s hs` admits a global section if and only if some
  generator `s i` is a unit in `R` (`hasSection_affineOpenCoverOfSpanRangeEqTop_iff`). Over
  `ℚ[X]`, `Spec (.of (Polynomial ℚ))` is nontrivial and carries explicit two-chart principal open
  covers `![1, X]` (split) and `![X, 1 - X]` (non-split), exhibiting strict refinement asymmetry.

## Main declarations

- `CategoryTheory.PreZeroHypercover.Hom.pullback₁`, `Hom.pullback₁_def`, `Hom.pullback₁_s₀`,
  `Hom.pullback₁_h₀`, `Hom.id_pullback₁`, `Hom.comp_pullback₁`: functorial base change of
  refinement morphisms along `g : T ⟶ S`.
- `CategoryTheory.PreZeroHypercover.Refines`, `CategoryTheory.PreZeroHypercover.refines_def`,
  `CategoryTheory.PreZeroHypercover.refines_iff_nonempty_hom`,
  `CategoryTheory.PreZeroHypercover.refines_iff`,
  `CategoryTheory.PreZeroHypercover.Refines.someHom`: universe-polymorphic refinement preorder on
  `PreZeroHypercover S` and choice of witnessing refinement morphism.
- `CategoryTheory.PreZeroHypercover.sum_refines_iff`, `refines_inter_iff`, `Refines.pullback₁`,
  `Refines.pullback₂`, `Refines.sieve₀_le`, `AlgebraicGeometry.QuasiCompactCover.of_refines`:
  join, meet, base-change, sieve-monotonicity, and scheme quasi-compactness laws.
- `CategoryTheory.PreZeroHypercover.HasSection`, `HasSection.idx`, `HasSection.sectionHom`,
  `singleton_id_refines_iff`, `sieve₀_eq_top_iff`, `hasSection_tfae`: global-section predicate,
  extracted witnesses, and three-way characterization.
- `CategoryTheory.PreZeroHypercover.HasSection.pullback₁`, `hasSection_pullback₁_self`,
  `refines_iff_forall_hasSection_pullback₁`: pullback stability, universal diagonal splitting, and
  refinement-splitting duality.
- `CategoryTheory.PreZeroHypercover.HasSection.isSeparatedFor`, `HasSection.isSheafFor`,
  `HasSection.amalgamate_eq`, `HasSection.isSheafFor_coyoneda`: unconditional presheaf separation
  and sheaf amalgamation.
- `AlgebraicGeometry.Scheme.hasSection_affineOpenCoverOfSpanRangeEqTop_iff`,
  `nontrivial_spec_polynomial`, `hasSection_affineOpenCover_one_X_rat`,
  `not_hasSection_affineOpenCover_X_oneSubX_rat`,
  `exists_openCover_hasSection_and_not_hasSection_spec_polynomial_rat`: unit criterion and
  `[Nontrivial]` witnesses on `Spec (.of (Polynomial ℚ))`.
-/

@[expose] public section

universe w'' w' w v u

namespace CategoryTheory

open Limits Opposite

namespace PreZeroHypercover


variable {C : Type u} [Category.{v} C] {S T : C}

/-- Base change of a refinement morphism `α : 𝒰.Hom 𝒱` along `g : T ⟶ S` on left pullbacks
`pullback g (𝒰.f i) ⟶ pullback g (𝒱.f (α.s₀ i))`. -/
noncomputable def Hom.pullback₁ {𝒰 : PreZeroHypercover.{w} S} {𝒱 : PreZeroHypercover.{w'} S}
    (α : 𝒰.Hom 𝒱) (g : T ⟶ S) [∀ i, HasPullback g (𝒰.f i)] [∀ j, HasPullback g (𝒱.f j)] :
    (𝒰.pullback₁ g).Hom (𝒱.pullback₁ g) where
  s₀ (i : 𝒰.I₀) := α.s₀ i
  h₀ (i : 𝒰.I₀) := (pullback.lift (pullback.fst g (𝒰.f i)) (pullback.snd g (𝒰.f i) ≫ α.h₀ i)
      (by rw [Category.assoc, α.w₀, pullback.condition]) :
      pullback g (𝒰.f i) ⟶ pullback g (𝒱.f (α.s₀ i)))
  w₀ (i : 𝒰.I₀) := pullback.lift_fst _ _ _

/-- Definitional unfolding of `PreZeroHypercover.Hom.pullback₁`. -/
theorem Hom.pullback₁_def {𝒰 : PreZeroHypercover.{w} S} {𝒱 : PreZeroHypercover.{w'} S}
    (α : 𝒰.Hom 𝒱) (g : T ⟶ S) [∀ i, HasPullback g (𝒰.f i)] [∀ j, HasPullback g (𝒱.f j)] :
    α.pullback₁ g =
      { s₀ := fun (i : 𝒰.I₀) ↦ α.s₀ i
        h₀ := fun (i : 𝒰.I₀) ↦
          (pullback.lift (pullback.fst g (𝒰.f i)) (pullback.snd g (𝒰.f i) ≫ α.h₀ i)
            (by rw [Category.assoc, α.w₀, pullback.condition]) :
            pullback g (𝒰.f i) ⟶ pullback g (𝒱.f (α.s₀ i)))
        w₀ := fun (i : 𝒰.I₀) ↦ pullback.lift_fst _ _ _ } := rfl

@[simp, grind =]
theorem Hom.pullback₁_s₀ {𝒰 : PreZeroHypercover.{w} S} {𝒱 : PreZeroHypercover.{w'} S}
    (α : 𝒰.Hom 𝒱) (g : T ⟶ S) [∀ i, HasPullback g (𝒰.f i)] [∀ j, HasPullback g (𝒱.f j)]
    (i : (𝒰.pullback₁ g).I₀) :
    (α.pullback₁ g).s₀ i = α.s₀ i := rfl

@[simp, grind =]
theorem Hom.pullback₁_h₀ {𝒰 : PreZeroHypercover.{w} S} {𝒱 : PreZeroHypercover.{w'} S}
    (α : 𝒰.Hom 𝒱) (g : T ⟶ S) [∀ i, HasPullback g (𝒰.f i)] [∀ j, HasPullback g (𝒱.f j)]
    (i : 𝒰.I₀) :
    ((α.pullback₁ g).h₀ i : pullback g (𝒰.f i) ⟶ pullback g (𝒱.f (α.s₀ i))) =
      (pullback.lift (pullback.fst g (𝒰.f i)) (pullback.snd g (𝒰.f i) ≫ α.h₀ i)
        (by rw [Category.assoc, α.w₀, pullback.condition]) :
        pullback g (𝒰.f i) ⟶ pullback g (𝒱.f (α.s₀ i))) := rfl

/-- First-projection law for the base-changed component morphism `(α.pullback₁ g).h₀ i`. -/
@[reassoc]
theorem Hom.pullback₁_h₀_fst {𝒰 : PreZeroHypercover.{w} S} {𝒱 : PreZeroHypercover.{w'} S}
    (α : 𝒰.Hom 𝒱) (g : T ⟶ S) [∀ i, HasPullback g (𝒰.f i)] [∀ j, HasPullback g (𝒱.f j)]
    (i : 𝒰.I₀) :
    ((α.pullback₁ g).h₀ i : pullback g (𝒰.f i) ⟶ pullback g (𝒱.f (α.s₀ i))) ≫
        pullback.fst g (𝒱.f (α.s₀ i)) = pullback.fst g (𝒰.f i) := pullback.lift_fst _ _ _

/-- Second-projection law for the base-changed component morphism `(α.pullback₁ g).h₀ i`. -/
@[reassoc]
theorem Hom.pullback₁_h₀_snd {𝒰 : PreZeroHypercover.{w} S} {𝒱 : PreZeroHypercover.{w'} S}
    (α : 𝒰.Hom 𝒱) (g : T ⟶ S) [∀ i, HasPullback g (𝒰.f i)] [∀ j, HasPullback g (𝒱.f j)]
    (i : 𝒰.I₀) :
    ((α.pullback₁ g).h₀ i : pullback g (𝒰.f i) ⟶ pullback g (𝒱.f (α.s₀ i))) ≫
        pullback.snd g (𝒱.f (α.s₀ i)) = pullback.snd g (𝒰.f i) ≫ α.h₀ i := pullback.lift_snd _ _ _

@[simp]
theorem Hom.id_pullback₁ (𝒰 : PreZeroHypercover.{w} S) (g : T ⟶ S)
    [∀ i, HasPullback g (𝒰.f i)] :
    (Hom.id 𝒰).pullback₁ g = Hom.id (𝒰.pullback₁ g) := by
  rw [Hom.pullback₁_def]
  refine Hom.ext' rfl fun (i : 𝒰.I₀) ↦ ?_
  dsimp only [Hom.id]
  change (pullback.lift (pullback.fst g (𝒰.f i)) (pullback.snd g (𝒰.f i) ≫ 𝟙 (𝒰.X i)) _ :
      pullback g (𝒰.f i) ⟶ pullback g (𝒰.f i)) =
    𝟙 (pullback g (𝒰.f i)) ≫ eqToHom rfl
  apply pullback.hom_ext <;> simp

@[simp]
theorem Hom.comp_pullback₁ {𝒰 : PreZeroHypercover.{w} S} {𝒱 : PreZeroHypercover.{w'} S}
    {𝒲 : PreZeroHypercover.{w''} S} (α : 𝒰.Hom 𝒱) (β : 𝒱.Hom 𝒲) (g : T ⟶ S)
    [∀ i, HasPullback g (𝒰.f i)] [∀ j, HasPullback g (𝒱.f j)] [∀ k, HasPullback g (𝒲.f k)] :
    (α.comp β).pullback₁ g = (α.pullback₁ g).comp (β.pullback₁ g) := by
  have hcomp : α.comp β = ⟨fun i ↦ β.s₀ (α.s₀ i), fun i ↦ α.h₀ i ≫ β.h₀ (α.s₀ i),
      fun i ↦ by simp⟩ := rfl
  rw [hcomp, Hom.pullback₁_def, Hom.pullback₁_def, Hom.pullback₁_def]
  refine Hom.ext' rfl fun (i : 𝒰.I₀) ↦ ?_
  change (pullback.lift (pullback.fst g (𝒰.f i))
      (pullback.snd g (𝒰.f i) ≫ α.h₀ i ≫ β.h₀ (α.s₀ i)) _ :
      pullback g (𝒰.f i) ⟶ pullback g (𝒲.f (β.s₀ (α.s₀ i)))) =
    ((pullback.lift (pullback.fst g (𝒰.f i)) (pullback.snd g (𝒰.f i) ≫ α.h₀ i) _ :
        pullback g (𝒰.f i) ⟶ pullback g (𝒱.f (α.s₀ i))) ≫
      (pullback.lift (pullback.fst g (𝒱.f (α.s₀ i)))
        (pullback.snd g (𝒱.f (α.s₀ i)) ≫ β.h₀ (α.s₀ i)) _ :
        pullback g (𝒱.f (α.s₀ i)) ⟶ pullback g (𝒲.f (β.s₀ (α.s₀ i))))) ≫ eqToHom rfl
  apply pullback.hom_ext <;> simp


/-- An indexed family `𝒰` over `S` refines `𝒱` if there exists a refinement morphism
`α : 𝒰.Hom 𝒱` over `S`. -/
def Refines (𝒰 : PreZeroHypercover.{w} S) (𝒱 : PreZeroHypercover.{w'} S) : Prop :=
  Nonempty (𝒰.Hom 𝒱)

/-- Definitional unfolding of `PreZeroHypercover.Refines`. -/
theorem refines_def (𝒰 : PreZeroHypercover.{w} S) (𝒱 : PreZeroHypercover.{w'} S) :
    𝒰.Refines 𝒱 = Nonempty (𝒰.Hom 𝒱) := rfl

/-- `𝒰.Refines 𝒱` is equivalent to nonemptiness of `𝒰.Hom 𝒱`. -/
@[grind =]
theorem refines_iff_nonempty_hom {𝒰 : PreZeroHypercover.{w} S} {𝒱 : PreZeroHypercover.{w'} S} :
    𝒰.Refines 𝒱 ↔ Nonempty (𝒰.Hom 𝒱) := Iff.rfl

/-- Explicit unpacked characterization of `𝒰.Refines 𝒱` in terms of an index map `s₀` and
commuting component morphisms `h₀ i : 𝒰.X i ⟶ 𝒱.X (s₀ i)`. -/
theorem refines_iff {𝒰 : PreZeroHypercover.{w} S} {𝒱 : PreZeroHypercover.{w'} S} :
    𝒰.Refines 𝒱 ↔ ∃ (s₀ : 𝒰.I₀ → 𝒱.I₀) (h₀ : ∀ i, 𝒰.X i ⟶ 𝒱.X (s₀ i)),
      ∀ i, h₀ i ≫ 𝒱.f (s₀ i) = 𝒰.f i :=
  ⟨fun ⟨α⟩ ↦ ⟨α.s₀, α.h₀, α.w₀⟩, fun ⟨s₀, h₀, w₀⟩ ↦ ⟨⟨s₀, h₀, w₀⟩⟩⟩

/-- Pointwise existential characterization of `𝒰.Refines 𝒱`: each leg `𝒰.f i` factors through
some leg `𝒱.f j`. -/
theorem refines_iff_forall_exists {𝒰 : PreZeroHypercover.{w} S} {𝒱 : PreZeroHypercover.{w'} S} :
    𝒰.Refines 𝒱 ↔ ∀ i : 𝒰.I₀, ∃ (j : 𝒱.I₀) (h : 𝒰.X i ⟶ 𝒱.X j), h ≫ 𝒱.f j = 𝒰.f i := by
  rw [refines_iff]
  refine ⟨fun ⟨s₀, h₀, w₀⟩ i ↦ ⟨s₀ i, h₀ i, w₀ i⟩, fun H ↦ ?_⟩
  choose s₀ h₀ w₀ using H
  exact ⟨s₀, h₀, w₀⟩

/-- Any refinement morphism `α : 𝒰.Hom 𝒱` witnesses `𝒰.Refines 𝒱`. -/
theorem Refines.of_hom {𝒰 : PreZeroHypercover.{w} S} {𝒱 : PreZeroHypercover.{w'} S}
    (α : 𝒰.Hom 𝒱) : 𝒰.Refines 𝒱 := ⟨α⟩

/-- Choice of a witnessing refinement morphism `𝒰.Hom 𝒱` from `h : 𝒰.Refines 𝒱`. -/
noncomputable def Refines.someHom {𝒰 : PreZeroHypercover.{w} S} {𝒱 : PreZeroHypercover.{w'} S}
    (h : 𝒰.Refines 𝒱) : 𝒰.Hom 𝒱 := Classical.choice h

/-- Refinement is reflexive on `PreZeroHypercover S`. -/
@[simp, grind .]
theorem Refines.refl (𝒰 : PreZeroHypercover.{w} S) : 𝒰.Refines 𝒰 := ⟨Hom.id 𝒰⟩

/-- Refinement is transitive across arbitrary index universes. -/
theorem Refines.trans {𝒰 : PreZeroHypercover.{w} S} {𝒱 : PreZeroHypercover.{w'} S}
    {𝒲 : PreZeroHypercover.{w''} S} (h₁ : 𝒰.Refines 𝒱) (h₂ : 𝒱.Refines 𝒲) :
    𝒰.Refines 𝒲 := by
  obtain ⟨α⟩ := h₁
  obtain ⟨β⟩ := h₂
  exact ⟨α.comp β⟩

/-- An isomorphism `𝒰 ≅ 𝒱` of pre-`0`-hypercovers induces a refinement `𝒰.Refines 𝒱`. -/
theorem Refines.of_iso {𝒰 𝒱 : PreZeroHypercover.{w} S} (e : 𝒰 ≅ 𝒱) : 𝒰.Refines 𝒱 := ⟨e.hom⟩

/-- Refinement is invariant on both sides under isomorphisms of pre-`0`-hypercovers. -/
theorem refines_congr {𝒰₁ 𝒰₂ : PreZeroHypercover.{w} S} {𝒱₁ 𝒱₂ : PreZeroHypercover.{w'} S}
    (e₁ : 𝒰₁ ≅ 𝒰₂) (e₂ : 𝒱₁ ≅ 𝒱₂) :
    𝒰₁.Refines 𝒱₁ ↔ 𝒰₂.Refines 𝒱₂ :=
  ⟨fun h ↦ (Refines.of_iso e₁.symm).trans (h.trans (Refines.of_iso e₂)),
   fun h ↦ (Refines.of_iso e₁).trans (h.trans (Refines.of_iso e₂.symm))⟩

/-- Restricting the index type along any map `f : ι → 𝒰.I₀` refines `𝒰`. -/
theorem restrictIndex_refines (𝒰 : PreZeroHypercover.{w} S) {ι : Type w'} (f : ι → 𝒰.I₀) :
    (𝒰.restrictIndex f).Refines 𝒰 := ⟨𝒰.restrictIndexHom f⟩

/-- Reindexing `𝒰` along an equivalence `e : ι ≃ 𝒰.I₀` refines `𝒰`. -/
theorem reindex_refines (𝒰 : PreZeroHypercover.{w} S) {ι : Type w'} (e : ι ≃ 𝒰.I₀) :
    (𝒰.reindex e).Refines 𝒰 := ⟨𝒰.restrictIndexHom e⟩

/-- Every pre-`0`-hypercover `𝒰` refines its reindexing `𝒰.reindex e`. -/
theorem refines_reindex (𝒰 : PreZeroHypercover.{w} S) {ι : Type w'} (e : ι ≃ 𝒰.I₀) :
    𝒰.Refines (𝒰.reindex e) := by
  refine ⟨{
    s₀ := e.symm
    h₀ := fun i ↦ eqToHom (show 𝒰.X i = (𝒰.reindex e).X (e.symm i) by simp)
    w₀ := fun i ↦ ?_ }⟩
  have aux : ∀ (j : ι) (hj : e j = i) (hX : 𝒰.X i = (𝒰.reindex e).X j),
      eqToHom hX ≫ (𝒰.reindex e).f j = 𝒰.f i := by
    rintro j rfl hX
    exact Category.id_comp (𝒰.f (e j))
  exact aux (e.symm i) (e.apply_symm_apply i) _

/-- Reindexing the source along an equivalence preserves `Refines`. -/
@[simp, grind =]
theorem reindex_refines_iff {𝒰 : PreZeroHypercover.{w} S} {𝒱 : PreZeroHypercover.{w''} S}
    {ι : Type w'} (e : ι ≃ 𝒰.I₀) :
    (𝒰.reindex e).Refines 𝒱 ↔ 𝒰.Refines 𝒱 :=
  ⟨fun h ↦ (refines_reindex 𝒰 e).trans h, fun h ↦ (reindex_refines 𝒰 e).trans h⟩

/-- Reindexing the target along an equivalence preserves `Refines`. -/
@[simp, grind =]
theorem refines_reindex_iff {𝒰 : PreZeroHypercover.{w} S} {𝒱 : PreZeroHypercover.{w'} S}
    {ι : Type w''} (e : ι ≃ 𝒱.I₀) :
    𝒰.Refines (𝒱.reindex e) ↔ 𝒰.Refines 𝒱 :=
  ⟨fun h ↦ h.trans (reindex_refines 𝒱 e), fun h ↦ h.trans (refines_reindex 𝒱 e)⟩

/-- Every pre-`0`-hypercover `𝒰` refines its deduplicated `𝒰.shrink`. -/
theorem refines_shrink (𝒰 : PreZeroHypercover.{w} S) : 𝒰.Refines 𝒰.shrink := ⟨𝒰.toShrink⟩

/-- The deduplicated `𝒰.shrink` refines `𝒰`. -/
theorem shrink_refines (𝒰 : PreZeroHypercover.{w} S) : 𝒰.shrink.Refines 𝒰 := ⟨𝒰.fromShrink⟩

/-- Deduplicating the source preserves `Refines`. -/
@[simp, grind =]
theorem shrink_refines_iff {𝒰 : PreZeroHypercover.{w} S} {𝒱 : PreZeroHypercover.{w'} S} :
    𝒰.shrink.Refines 𝒱 ↔ 𝒰.Refines 𝒱 :=
  ⟨fun h ↦ (refines_shrink 𝒰).trans h, fun h ↦ (shrink_refines 𝒰).trans h⟩

/-- Deduplicating the target preserves `Refines`. -/
@[simp, grind =]
theorem refines_shrink_iff {𝒰 : PreZeroHypercover.{w} S} {𝒱 : PreZeroHypercover.{w'} S} :
    𝒰.Refines 𝒱.shrink ↔ 𝒰.Refines 𝒱 :=
  ⟨fun h ↦ h.trans (shrink_refines 𝒱), fun h ↦ h.trans (refines_shrink 𝒱)⟩

/-- Any composed family `𝒰.bind F` refines the base family `𝒰` via `(i, k) ↦ i` and leg
`(F i).f k`. -/
theorem bind_refines (𝒰 : PreZeroHypercover.{w} S) (F : ∀ i, PreZeroHypercover.{w'} (𝒰.X i)) :
    (𝒰.bind F).Refines 𝒰 := ⟨⟨fun ij ↦ ij.1, fun ij ↦ (F ij.1).f ij.2, fun _ ↦ rfl⟩⟩

/-- The empty family `empty S` refines every family `𝒰` over `S`. -/
@[simp, grind .]
theorem empty_refines (𝒰 : PreZeroHypercover.{w} S) : (empty.{w'} S).Refines 𝒰 :=
  ⟨⟨PEmpty.elim, fun i ↦ i.elim, fun i ↦ i.elim⟩⟩

/-- A family `𝒰` refines the empty family `empty S` if and only if `𝒰.I₀` is empty. -/
@[simp, grind =]
theorem refines_empty_iff (𝒰 : PreZeroHypercover.{w} S) :
    𝒰.Refines (empty.{w'} S) ↔ IsEmpty 𝒰.I₀ := by
  refine ⟨fun ⟨α⟩ ↦ ⟨fun i ↦ (α.s₀ i).elim⟩, fun h ↦ ?_⟩
  exact ⟨⟨fun i ↦ (h.false i).elim, fun i ↦ (h.false i).elim, fun i ↦ (h.false i).elim⟩⟩

/-- Every family `𝒰` over `S` refines the identity singleton family `singleton (𝟙 S)`. -/
@[simp, grind .]
theorem refines_singleton_id (𝒰 : PreZeroHypercover.{w} S) :
    𝒰.Refines (singleton.{w'} (𝟙 S)) :=
  ⟨⟨fun _ ↦ PUnit.unit, 𝒰.f, fun i ↦ Category.comp_id (𝒰.f i)⟩⟩

/-- Refinement is monotone on generated sieves `sieve₀`. -/
theorem Refines.sieve₀_le {𝒰 : PreZeroHypercover.{w} S} {𝒱 : PreZeroHypercover.{w'} S}
    (h : 𝒰.Refines 𝒱) : 𝒰.sieve₀ ≤ 𝒱.sieve₀ := by
  obtain ⟨α⟩ := h
  exact α.sieve₀_le_sieve₀

/-- Mutually refining families generate the same sieve on `S`. -/
theorem sieve₀_eq_of_refines_of_refines {𝒰 : PreZeroHypercover.{w} S}
    {𝒱 : PreZeroHypercover.{w'} S} (h₁ : 𝒰.Refines 𝒱) (h₂ : 𝒱.Refines 𝒰) :
    𝒰.sieve₀ = 𝒱.sieve₀ := le_antisymm h₁.sieve₀_le h₂.sieve₀_le

/-- The left summand `𝒰` refines the disjoint-sum family `𝒰.sum 𝒱`. -/
theorem refines_sum_left (𝒰 : PreZeroHypercover.{w} S) (𝒱 : PreZeroHypercover.{w'} S) :
    𝒰.Refines (𝒰.sum 𝒱) := ⟨sumInl 𝒰 𝒱⟩

/-- The right summand `𝒱` refines the disjoint-sum family `𝒰.sum 𝒱`. -/
theorem refines_sum_right (𝒰 : PreZeroHypercover.{w} S) (𝒱 : PreZeroHypercover.{w'} S) :
    𝒱.Refines (𝒰.sum 𝒱) := ⟨sumInr 𝒰 𝒱⟩

/-- Universal join property of `PreZeroHypercover.sum`: `𝒰.sum 𝒱` refines `𝒲` if and only if both
`𝒰` and `𝒱` refine `𝒲`. -/
@[simp, grind =]
theorem sum_refines_iff {𝒰 : PreZeroHypercover.{w} S} {𝒱 : PreZeroHypercover.{w'} S}
    {𝒲 : PreZeroHypercover.{w''} S} :
    (𝒰.sum 𝒱).Refines 𝒲 ↔ 𝒰.Refines 𝒲 ∧ 𝒱.Refines 𝒲 :=
  ⟨fun h ↦ ⟨(refines_sum_left 𝒰 𝒱).trans h, (refines_sum_right 𝒰 𝒱).trans h⟩,
   fun ⟨⟨α⟩, ⟨β⟩⟩ ↦ ⟨sumLift α β⟩⟩

/-- The pairwise fiber-product family `𝒰.inter 𝒱` refines its left factor `𝒰`. -/
theorem inter_refines_left (𝒰 : PreZeroHypercover.{w} S) (𝒱 : PreZeroHypercover.{w'} S)
    [∀ i j, HasPullback (𝒰.f i) (𝒱.f j)] :
    (𝒰.inter 𝒱).Refines 𝒰 := ⟨interFst 𝒰 𝒱⟩

/-- The pairwise fiber-product family `𝒰.inter 𝒱` refines its right factor `𝒱`. -/
theorem inter_refines_right (𝒰 : PreZeroHypercover.{w} S) (𝒱 : PreZeroHypercover.{w'} S)
    [∀ i j, HasPullback (𝒰.f i) (𝒱.f j)] :
    (𝒰.inter 𝒱).Refines 𝒱 := ⟨interSnd 𝒰 𝒱⟩

/-- Universal meet property of `PreZeroHypercover.inter`: `𝒲` refines `𝒰.inter 𝒱` if and only if
`𝒲` refines both `𝒰` and `𝒱`. -/
@[simp, grind =]
theorem refines_inter_iff {𝒰 : PreZeroHypercover.{w} S} {𝒱 : PreZeroHypercover.{w'} S}
    {𝒲 : PreZeroHypercover.{w''} S} [∀ i j, HasPullback (𝒰.f i) (𝒱.f j)] :
    𝒲.Refines (𝒰.inter 𝒱) ↔ 𝒲.Refines 𝒰 ∧ 𝒲.Refines 𝒱 :=
  ⟨fun h ↦ ⟨h.trans (inter_refines_left 𝒰 𝒱), h.trans (inter_refines_right 𝒰 𝒱)⟩,
   fun ⟨⟨α⟩, ⟨β⟩⟩ ↦ ⟨interLift α β⟩⟩

/-- Any functor `F : C ⥤ D` preserves refinement of pre-`0`-hypercovers. -/
theorem Refines.map {D : Type*} [Category* D] (F : C ⥤ D)
    {𝒰 : PreZeroHypercover.{w} S} {𝒱 : PreZeroHypercover.{w'} S} (h : 𝒰.Refines 𝒱) :
    (𝒰.map F).Refines (𝒱.map F) := by
  obtain ⟨α⟩ := h
  refine ⟨{
    s₀ := fun (i : 𝒰.I₀) ↦ α.s₀ i
    h₀ := fun (i : 𝒰.I₀) ↦ F.map (α.h₀ i)
    w₀ := fun (i : 𝒰.I₀) ↦ by
      change F.map (α.h₀ i) ≫ F.map (𝒱.f (α.s₀ i)) = F.map (𝒰.f i)
      rw [← F.map_comp, α.w₀] }⟩

/-- Left pullback `pullback₁ g` along `g : T ⟶ S` preserves refinement of pre-`0`-hypercovers. -/
theorem Refines.pullback₁ {𝒰 : PreZeroHypercover.{w} S} {𝒱 : PreZeroHypercover.{w'} S}
    (h : 𝒰.Refines 𝒱) (g : T ⟶ S)
    [∀ i, HasPullback g (𝒰.f i)] [∀ j, HasPullback g (𝒱.f j)] :
    (𝒰.pullback₁ g).Refines (𝒱.pullback₁ g) := by
  obtain ⟨α⟩ := h
  exact ⟨α.pullback₁ g⟩

/-- Right pullback `pullback₂ g` along `g : T ⟶ S` preserves refinement of pre-`0`-hypercovers. -/
theorem Refines.pullback₂ {𝒰 : PreZeroHypercover.{w} S} {𝒱 : PreZeroHypercover.{w'} S}
    (h : 𝒰.Refines 𝒱) (g : T ⟶ S)
    [∀ i, HasPullback (𝒰.f i) g] [∀ j, HasPullback (𝒱.f j) g] :
    (𝒰.pullback₂ g).Refines (𝒱.pullback₂ g) := by
  obtain ⟨α⟩ := h
  refine ⟨{
    s₀ := fun (i : 𝒰.I₀) ↦ α.s₀ i
    h₀ := fun (i : 𝒰.I₀) ↦
      (pullback.lift (pullback.fst (𝒰.f i) g ≫ α.h₀ i) (pullback.snd (𝒰.f i) g)
        (by rw [Category.assoc, α.w₀, pullback.condition]) :
        pullback (𝒰.f i) g ⟶ pullback (𝒱.f (α.s₀ i)) g)
    w₀ := fun (i : 𝒰.I₀) ↦ pullback.lift_snd _ _ _ }⟩


/-- An indexed family `𝒰` over `S` admits a global section (or is split) if there exist an index
`i : 𝒰.I₀` and a morphism `s : S ⟶ 𝒰.X i` such that `s ≫ 𝒰.f i = 𝟙 S`. -/
def HasSection (𝒰 : PreZeroHypercover.{w} S) : Prop := ∃ (i : 𝒰.I₀) (s : S ⟶ 𝒰.X i), s ≫ 𝒰.f i = 𝟙 S

/-- Definitional unfolding of `PreZeroHypercover.HasSection`. -/
theorem hasSection_def (𝒰 : PreZeroHypercover.{w} S) :
    𝒰.HasSection = ∃ (i : 𝒰.I₀) (s : S ⟶ 𝒰.X i), s ≫ 𝒰.f i = 𝟙 S := rfl

/-- Explicit existential characterization of `𝒰.HasSection`. -/
@[grind =]
theorem hasSection_iff {𝒰 : PreZeroHypercover.{w} S} :
    𝒰.HasSection ↔ ∃ (i : 𝒰.I₀) (s : S ⟶ 𝒰.X i), s ≫ 𝒰.f i = 𝟙 S := Iff.rfl

/-- `𝒰` admits a global section if and only if at least one leg `𝒰.f i` is a split epimorphism. -/
theorem hasSection_iff_exists_isSplitEpi {𝒰 : PreZeroHypercover.{w} S} :
    𝒰.HasSection ↔ ∃ i : 𝒰.I₀, IsSplitEpi (𝒰.f i) :=
  ⟨fun ⟨i, s, hs⟩ ↦ ⟨i, .mk' ⟨s, hs⟩⟩, fun ⟨i, _⟩ ↦ ⟨i, section_ (𝒰.f i), IsSplitEpi.id (𝒰.f i)⟩⟩

/-- An explicit right-inverse `s : S ⟶ 𝒰.X i` (`s ≫ 𝒰.f i = 𝟙 S`) witnesses `𝒰.HasSection`. -/
theorem HasSection.of_section {𝒰 : PreZeroHypercover.{w} S} (i : 𝒰.I₀) (s : S ⟶ 𝒰.X i)
    (hs : s ≫ 𝒰.f i = 𝟙 S) : 𝒰.HasSection := ⟨i, s, hs⟩

/-- If `𝒰.f i` is a split epimorphism for some `i : 𝒰.I₀`, then `𝒰` admits a global section. -/
theorem hasSection_of_isSplitEpi {𝒰 : PreZeroHypercover.{w} S} (i : 𝒰.I₀)
    [IsSplitEpi (𝒰.f i)] : 𝒰.HasSection := ⟨i, section_ (𝒰.f i), IsSplitEpi.id (𝒰.f i)⟩

/-- If `𝒰.f i` is an isomorphism for some `i : 𝒰.I₀`, then `𝒰` admits a global section. -/
theorem hasSection_of_isIso {𝒰 : PreZeroHypercover.{w} S} (i : 𝒰.I₀)
    [IsIso (𝒰.f i)] : 𝒰.HasSection := ⟨i, inv (𝒰.f i), IsIso.inv_hom_id (𝒰.f i)⟩

/-- Chosen index `i : 𝒰.I₀` witnessing `h : 𝒰.HasSection`. -/
noncomputable def HasSection.idx {𝒰 : PreZeroHypercover.{w} S} (h : 𝒰.HasSection) : 𝒰.I₀ := h.choose

/-- Chosen section morphism `S ⟶ 𝒰.X h.idx` witnessing `h : 𝒰.HasSection`. -/
noncomputable def HasSection.sectionHom {𝒰 : PreZeroHypercover.{w} S} (h : 𝒰.HasSection) :
    S ⟶ 𝒰.X h.idx := h.choose_spec.choose

/-- The chosen section `h.sectionHom` is a right-inverse to `𝒰.f h.idx`. -/
@[reassoc (attr := simp)]
theorem HasSection.sectionHom_f {𝒰 : PreZeroHypercover.{w} S} (h : 𝒰.HasSection) :
    h.sectionHom ≫ 𝒰.f h.idx = 𝟙 S := h.choose_spec.choose_spec

/-- The leg `𝒰.f h.idx` at the chosen witness index `h.idx` is a split epimorphism. -/
theorem HasSection.isSplitEpi_f {𝒰 : PreZeroHypercover.{w} S} (h : 𝒰.HasSection) :
    IsSplitEpi (𝒰.f h.idx) := .mk' ⟨h.sectionHom, h.sectionHom_f⟩

/-- Any split pre-`0`-hypercover `𝒰` has a nonempty index type `𝒰.I₀`. -/
theorem HasSection.nonempty_I₀ {𝒰 : PreZeroHypercover.{w} S} (h : 𝒰.HasSection) :
    Nonempty 𝒰.I₀ := ⟨h.idx⟩

/-- The identity singleton family `singleton (𝟙 S)` refines `𝒰` if and only if `𝒰` admits a
global section. -/
@[simp, grind =]
theorem singleton_id_refines_iff {𝒰 : PreZeroHypercover.{w} S} :
    (singleton.{w'} (𝟙 S)).Refines 𝒰 ↔ 𝒰.HasSection :=
  ⟨fun ⟨α⟩ ↦ ⟨α.s₀ PUnit.unit, α.h₀ PUnit.unit, α.w₀ PUnit.unit⟩,
   fun h ↦ ⟨⟨fun _ ↦ h.idx, fun _ ↦ h.sectionHom, fun _ ↦ h.sectionHom_f⟩⟩⟩

/-- The sieve `𝒰.sieve₀` generated by `𝒰` equals the maximal sieve `⊤` on `S` if and only if `𝒰`
admits a global section. -/
theorem sieve₀_eq_top_iff {𝒰 : PreZeroHypercover.{w} S} :
    𝒰.sieve₀ = ⊤ ↔ 𝒰.HasSection := by
  rw [← Sieve.id_mem_iff_eq_top, Sieve.mem_ofArrows_iff, hasSection_iff]
  exact exists_congr fun _ ↦ exists_congr fun _ ↦ eq_comm

/-- Three-way equivalence characterizing split families: `𝒰.HasSection`, refinement of `𝒰` by
`singleton (𝟙 S)`, and maximality `𝒰.sieve₀ = ⊤` of the generated sieve. -/
theorem hasSection_tfae (𝒰 : PreZeroHypercover.{w} S) :
    List.TFAE [𝒰.HasSection, (singleton.{0} (𝟙 S)).Refines 𝒰, 𝒰.sieve₀ = ⊤] := by
  tfae_have 1 ↔ 2 := singleton_id_refines_iff.symm
  tfae_have 1 ↔ 3 := sieve₀_eq_top_iff.symm
  tfae_finish

/-- Global sections transfer forward along refinements: if `𝒰.Refines 𝒱` and `𝒰.HasSection`, then
`𝒱.HasSection`. -/
theorem HasSection.of_refines {𝒰 : PreZeroHypercover.{w} S} {𝒱 : PreZeroHypercover.{w'} S}
    (h : 𝒰.Refines 𝒱) (h𝒰 : 𝒰.HasSection) : 𝒱.HasSection :=
  singleton_id_refines_iff.{0}.mp ((singleton_id_refines_iff.{0}.mpr h𝒰).trans h)

/-- `HasSection` is invariant under isomorphism of pre-`0`-hypercovers. -/
theorem hasSection_congr {𝒰 𝒱 : PreZeroHypercover.{w} S} (e : 𝒰 ≅ 𝒱) :
    𝒰.HasSection ↔ 𝒱.HasSection :=
  ⟨fun h ↦ h.of_refines (.of_iso e), fun h ↦ h.of_refines (.of_iso e.symm)⟩

@[simp, grind =]
theorem hasSection_reindex_iff {𝒰 : PreZeroHypercover.{w} S} {ι : Type w'} (e : ι ≃ 𝒰.I₀) :
    (𝒰.reindex e).HasSection ↔ 𝒰.HasSection := by
  rw [← singleton_id_refines_iff.{0}, refines_reindex_iff, singleton_id_refines_iff]

@[simp, grind =]
theorem hasSection_shrink_iff {𝒰 : PreZeroHypercover.{w} S} :
    𝒰.shrink.HasSection ↔ 𝒰.HasSection := by
  rw [← singleton_id_refines_iff.{0}, refines_shrink_iff, singleton_id_refines_iff]

/-- A disjoint-sum family `𝒰.sum 𝒱` admits a global section if and only if `𝒰` or `𝒱` admits a
global section. -/
@[simp, grind =]
theorem hasSection_sum_iff {𝒰 : PreZeroHypercover.{w} S} {𝒱 : PreZeroHypercover.{w'} S} :
    (𝒰.sum 𝒱).HasSection ↔ 𝒰.HasSection ∨ 𝒱.HasSection := by
  refine ⟨?_, ?_⟩
  · rintro ⟨i | j, s, hs⟩
    · exact Or.inl ⟨i, s, hs⟩
    · exact Or.inr ⟨j, s, hs⟩
  · rintro (h | h)
    · exact h.of_refines (refines_sum_left 𝒰 𝒱)
    · exact h.of_refines (refines_sum_right 𝒰 𝒱)

/-- A pairwise fiber-product family `𝒰.inter 𝒱` admits a global section if and only if both `𝒰`
and `𝒱` admit global sections. -/
@[simp, grind =]
theorem hasSection_inter_iff {𝒰 : PreZeroHypercover.{w} S} {𝒱 : PreZeroHypercover.{w'} S}
    [∀ i j, HasPullback (𝒰.f i) (𝒱.f j)] :
    (𝒰.inter 𝒱).HasSection ↔ 𝒰.HasSection ∧ 𝒱.HasSection := by
  rw [← singleton_id_refines_iff.{0}, refines_inter_iff, singleton_id_refines_iff,
    singleton_id_refines_iff]

/-- The empty family `empty S` never admits a global section. -/
@[simp]
theorem not_hasSection_empty : ¬ (empty.{w} S).HasSection := by
  rintro ⟨i, -⟩
  exact i.elim

/-- A singleton family `singleton f` admits a global section if and only if `f` is a split
epimorphism. -/
@[simp, grind =]
theorem hasSection_singleton_iff {X : C} (f : X ⟶ S) :
    (singleton.{w} f).HasSection ↔ IsSplitEpi f := by
  rw [hasSection_iff_exists_isSplitEpi]
  exact ⟨fun ⟨_, hf⟩ ↦ hf, fun hf ↦ ⟨PUnit.unit, hf⟩⟩

/-- Any functor `F : C ⥤ D` preserves `HasSection`. -/
theorem HasSection.map {D : Type*} [Category* D] (F : C ⥤ D) {𝒰 : PreZeroHypercover.{w} S}
    (h : 𝒰.HasSection) : (𝒰.map F).HasSection := by
  refine ⟨(h.idx : (𝒰.map F).I₀), F.map h.sectionHom, ?_⟩
  change F.map h.sectionHom ≫ F.map (𝒰.f h.idx) = 𝟙 (F.obj S)
  rw [← F.map_comp, h.sectionHom_f, F.map_id]

/-- Left pullback `pullback₁ g` along `g : T ⟶ S` preserves `HasSection`. -/
theorem HasSection.pullback₁ {𝒰 : PreZeroHypercover.{w} S} (h : 𝒰.HasSection) (g : T ⟶ S)
    [∀ i, HasPullback g (𝒰.f i)] :
    (𝒰.pullback₁ g).HasSection :=
  ⟨h.idx, pullback.lift (𝟙 T) (g ≫ h.sectionHom) (by simp), pullback.lift_fst _ _ _⟩

/-- Right pullback `pullback₂ g` along `g : T ⟶ S` preserves `HasSection`. -/
theorem HasSection.pullback₂ {𝒰 : PreZeroHypercover.{w} S} (h : 𝒰.HasSection) (g : T ⟶ S)
    [∀ i, HasPullback (𝒰.f i) g] :
    (𝒰.pullback₂ g).HasSection :=
  ⟨h.idx, pullback.lift (g ≫ h.sectionHom) (𝟙 T) (by simp), pullback.lift_snd _ _ _⟩

/-- Universal pullback splitting (`pullback₁`): pulling back any family `𝒰` along one of its own
legs `𝒰.f i` admits a global section over `𝒰.X i` via `pullback.diagonal (𝒰.f i)`. -/
@[simp, grind .]
theorem hasSection_pullback₁_self (𝒰 : PreZeroHypercover.{w} S) (i : 𝒰.I₀)
    [∀ j, HasPullback (𝒰.f i) (𝒰.f j)] :
    (𝒰.pullback₁ (𝒰.f i)).HasSection :=
  ⟨i, pullback.diagonal (𝒰.f i), pullback.diagonal_fst (𝒰.f i)⟩

/-- Universal pullback splitting (`pullback₂`): pulling back any family `𝒰` on the right along one
of its own legs `𝒰.f i` admits a global section over `𝒰.X i` via `pullback.diagonal (𝒰.f i)`. -/
@[simp, grind .]
theorem hasSection_pullback₂_self (𝒰 : PreZeroHypercover.{w} S) (i : 𝒰.I₀)
    [∀ j, HasPullback (𝒰.f j) (𝒰.f i)] :
    (𝒰.pullback₂ (𝒰.f i)).HasSection :=
  ⟨i, pullback.diagonal (𝒰.f i), pullback.diagonal_snd (𝒰.f i)⟩

/-- Refinement-splitting duality (`pullback₁`): when pullbacks `𝒰.X i ×_S 𝒱.X j` exist, `𝒰`
refines `𝒱` if and only if `𝒱.pullback₁ (𝒰.f i)` admits a global section over `𝒰.X i` for every
`i : 𝒰.I₀`. -/
theorem refines_iff_forall_hasSection_pullback₁ {𝒰 : PreZeroHypercover.{w} S}
    {𝒱 : PreZeroHypercover.{w'} S} [∀ i j, HasPullback (𝒰.f i) (𝒱.f j)] :
    𝒰.Refines 𝒱 ↔ ∀ i : 𝒰.I₀, (𝒱.pullback₁ (𝒰.f i)).HasSection := by
  refine ⟨fun ⟨α⟩ i ↦ ⟨α.s₀ i, pullback.lift (𝟙 (𝒰.X i)) (α.h₀ i) (by simp),
      pullback.lift_fst _ _ _⟩, fun H ↦ ?_⟩
  have H' : ∀ i : 𝒰.I₀, ∃ (j : 𝒱.I₀) (s : 𝒰.X i ⟶ pullback (𝒰.f i) (𝒱.f j)),
      s ≫ pullback.fst (𝒰.f i) (𝒱.f j) = 𝟙 (𝒰.X i) := H
  choose s₀ s hs using H'
  refine ⟨⟨s₀, fun i ↦ s i ≫ pullback.snd (𝒰.f i) (𝒱.f (s₀ i)), fun i ↦ ?_⟩⟩
  rw [Category.assoc, ← pullback.condition, ← Category.assoc, hs i, Category.id_comp]

/-- Refinement-splitting duality (`pullback₂`): when pullbacks `𝒱.X j ×_S 𝒰.X i` exist, `𝒰`
refines `𝒱` if and only if `𝒱.pullback₂ (𝒰.f i)` admits a global section over `𝒰.X i` for every
`i : 𝒰.I₀`. -/
theorem refines_iff_forall_hasSection_pullback₂ {𝒰 : PreZeroHypercover.{w} S}
    {𝒱 : PreZeroHypercover.{w'} S} [∀ i j, HasPullback (𝒱.f j) (𝒰.f i)] :
    𝒰.Refines 𝒱 ↔ ∀ i : 𝒰.I₀, (𝒱.pullback₂ (𝒰.f i)).HasSection := by
  refine ⟨fun ⟨α⟩ i ↦ ⟨α.s₀ i, pullback.lift (α.h₀ i) (𝟙 (𝒰.X i)) (by simp),
      pullback.lift_snd _ _ _⟩, fun H ↦ ?_⟩
  have H' : ∀ i : 𝒰.I₀, ∃ (j : 𝒱.I₀) (s : 𝒰.X i ⟶ pullback (𝒱.f j) (𝒰.f i)),
      s ≫ pullback.snd (𝒱.f j) (𝒰.f i) = 𝟙 (𝒰.X i) := H
  choose s₀ s hs using H'
  refine ⟨⟨s₀, fun i ↦ s i ≫ pullback.fst (𝒱.f (s₀ i)) (𝒰.f i), fun i ↦ ?_⟩⟩
  rw [Category.assoc, pullback.condition, ← Category.assoc, hs i, Category.id_comp]

/-- Unconditional presheaf separation: without any pullback or Grothendieck topology assumptions on
`C`, any family `𝒰` admitting a global section satisfies `𝒰.presieve₀.IsSeparatedFor P` for every
`Type*`-valued presheaf `P`. -/
theorem HasSection.isSeparatedFor {𝒰 : PreZeroHypercover.{w} S} (h : 𝒰.HasSection)
    (P : Cᵒᵖ ⥤ Type*) :
    𝒰.presieve₀.IsSeparatedFor P := by
  rw [Presieve.isSeparatedFor_iff_generate]
  change (𝒰.sieve₀ : Presieve S).IsSeparatedFor P
  rw [sieve₀_eq_top_iff.mpr h, Sieve.arrows_top]
  exact Presieve.isSeparatedFor_top P

/-- Unconditional sheaf descent: without any pullback or Grothendieck topology assumptions on `C`,
any family `𝒰` admitting a global section satisfies `𝒰.presieve₀.IsSheafFor P` for every
`Type*`-valued presheaf `P`. -/
theorem HasSection.isSheafFor {𝒰 : PreZeroHypercover.{w} S} (h : 𝒰.HasSection)
    (P : Cᵒᵖ ⥤ Type*) :
    𝒰.presieve₀.IsSheafFor P := by
  rw [Presieve.isSheafFor_iff_generate]
  change (𝒰.sieve₀ : Presieve S).IsSheafFor P
  rw [sieve₀_eq_top_iff.mpr h, Sieve.arrows_top]
  exact Presieve.isSheafFor_top P

/-- Explicit amalgamation formula on a split family: the unique glued section of a compatible
family `x` on `𝒰.presieve₀` equals `P.map h.sectionHom.op (x (𝒰.f h.idx) _)`. -/
theorem HasSection.amalgamate_eq {𝒰 : PreZeroHypercover.{w} S} (h : 𝒰.HasSection)
    (P : Cᵒᵖ ⥤ Type*) (x : Presieve.FamilyOfElements P 𝒰.presieve₀) (hx : x.Compatible) :
    (h.isSheafFor P).amalgamate x hx =
      P.map h.sectionHom.op (x (𝒰.f h.idx) (presieve₀_f 𝒰 h.idx)) := by
  have h1 : P.map (𝒰.f h.idx).op ((h.isSheafFor P).amalgamate x hx) =
      x (𝒰.f h.idx) (presieve₀_f 𝒰 h.idx) :=
    (h.isSheafFor P).valid_glue hx (𝒰.f h.idx) (presieve₀_f 𝒰 h.idx)
  have h2 := congrArg (P.map h.sectionHom.op) h1
  rw [← comp_apply, ← P.map_comp, ← op_comp, h.sectionHom_f, op_id, P.map_id, id_apply] at h2
  exact h2

/-- Category-valued separation on a split family: for any category `A`, functor `F : Cᵒᵖ ⥤ A`, and
test object `M : A`, `F ⋙ coyoneda.obj (.op M)` is separated for `𝒰.presieve₀`. -/
theorem HasSection.isSeparatedFor_coyoneda {A : Type*} [Category* A]
    {𝒰 : PreZeroHypercover.{w} S} (h : 𝒰.HasSection) (F : Cᵒᵖ ⥤ A) (M : A) :
    𝒰.presieve₀.IsSeparatedFor (F ⋙ coyoneda.obj (.op M)) :=
  h.isSeparatedFor (F ⋙ coyoneda.obj (.op M))

/-- Category-valued sheaf condition on a split family: for any category `A`, functor `F : Cᵒᵖ ⥤ A`,
and test object `M : A`, `F ⋙ coyoneda.obj (.op M)` is a sheaf for `𝒰.presieve₀` without assuming
pullbacks in `C`. -/
theorem HasSection.isSheafFor_coyoneda {A : Type*} [Category* A]
    {𝒰 : PreZeroHypercover.{w} S} (h : 𝒰.HasSection) (F : Cᵒᵖ ⥤ A) (M : A) :
    𝒰.presieve₀.IsSheafFor (F ⋙ coyoneda.obj (.op M)) := h.isSheafFor (F ⋙ coyoneda.obj (.op M))

/-- Morphisms out of `S` are jointly detected by precomposition along any split family `𝒰`. -/
theorem HasSection.hom_ext {𝒰 : PreZeroHypercover.{w} S} (h : 𝒰.HasSection) {Y : C}
    {g₁ g₂ : S ⟶ Y} (H : ∀ i : 𝒰.I₀, 𝒰.f i ≫ g₁ = 𝒰.f i ≫ g₂) :
    g₁ = g₂ := by
  calc
    g₁ = (h.sectionHom ≫ 𝒰.f h.idx) ≫ g₁ := by simp
    _ = h.sectionHom ≫ 𝒰.f h.idx ≫ g₂ := by rw [Category.assoc, H h.idx]
    _ = g₂ := by simp


end PreZeroHypercover

end CategoryTheory

namespace AlgebraicGeometry

open CategoryTheory

section QuasiCompact

variable {S : Scheme.{u}}

/-- Quasi-compactness of pre-`0`-hypercovers of schemes transfers forward along refinements: if
`𝒰.Refines 𝒱` and `QuasiCompactCover 𝒰`, then `QuasiCompactCover 𝒱`. -/
theorem QuasiCompactCover.of_refines {𝒰 : PreZeroHypercover.{v} S}
    {𝒱 : PreZeroHypercover.{w} S} (h : 𝒰.Refines 𝒱) (h𝒰 : QuasiCompactCover 𝒰) :
    QuasiCompactCover 𝒱 := by
  have : QuasiCompactCover 𝒰 := h𝒰
  obtain ⟨α⟩ := h
  exact QuasiCompactCover.of_hom α

end QuasiCompact

namespace Scheme


private lemma isIso_specMap_localizationAway_of_isUnit {R : CommRingCat.{u}} {r : R}
    (hr : IsUnit r) :
    IsIso (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r)))) := by
  let ψ : Localization.Away r →+* R :=
    IsLocalization.lift (M := Submonoid.powers r) (g := RingHom.id R)
      (fun ⟨_, n, hn⟩ ↦ hn ▸ hr.pow n)
  have hcomp₁ : ψ.comp (algebraMap R (Localization.Away r)) = RingHom.id R :=
    IsLocalization.lift_comp _
  have hcomp₂ :
      (algebraMap R (Localization.Away r)).comp ψ = RingHom.id (Localization.Away r) := by
    refine IsLocalization.ringHom_ext (Submonoid.powers r) ?_
    rw [RingHom.comp_assoc, hcomp₁, RingHom.comp_id, RingHom.id_comp]
  have hiso : IsIso (CommRingCat.ofHom (algebraMap R (Localization.Away r))) :=
    ⟨⟨CommRingCat.ofHom ψ, CommRingCat.hom_ext hcomp₁, CommRingCat.hom_ext hcomp₂⟩⟩
  exact inferInstance

private lemma isUnit_of_isSplitEpi_specMap_localizationAway {R : CommRingCat.{u}} {r : R}
    (h : IsSplitEpi (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r))))) :
    IsUnit r := by
  let φ := Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r)))
  let σ : Spec R ⟶ Spec (.of (Localization.Away r)) := @section_ _ _ _ _ φ h
  have hσ : σ ≫ φ = 𝟙 (Spec R) := @IsSplitEpi.id _ _ _ _ φ h
  have hnot_mem : ∀ p : PrimeSpectrum R, r ∉ p.asIdeal := by
    intro p
    have hp : φ.base (σ.base p) = p := congr(($hσ).base p)
    have hrange :
        p ∈ Set.range (PrimeSpectrum.comap (algebraMap R (Localization.Away r))) := ⟨σ.base p, hp⟩
    rw [PrimeSpectrum.localization_away_comap_range (Localization.Away r) r] at hrange
    exact hrange
  rw [← Ideal.span_singleton_eq_top]
  by_contra hne
  obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal (Ideal.span ({r} : Set R)) hne
  exact hnot_mem ⟨𝔪, h𝔪.isPrime⟩ (hle (Ideal.subset_span (Set.mem_singleton r)))

/-- For a commutative ring `R` and a family `s : ι → R` spanning the unit ideal `⊤`, the principal
affine open cover `Scheme.affineOpenCoverOfSpanRangeEqTop s hs` of `Spec R` admits a global section
if and only if at least one generator `s i` is a unit in `R`. -/
theorem hasSection_affineOpenCoverOfSpanRangeEqTop_iff {R : CommRingCat.{u}} {ι : Type*}
    (s : ι → R) (hs : Ideal.span (Set.range s) = ⊤) :
    (Scheme.affineOpenCoverOfSpanRangeEqTop s hs).openCover.toPreZeroHypercover.HasSection ↔
      ∃ i : ι, IsUnit (s i) := by
  rw [PreZeroHypercover.hasSection_iff_exists_isSplitEpi]
  refine exists_congr fun i ↦ ⟨isUnit_of_isSplitEpi_specMap_localizationAway, fun hi ↦ ?_⟩
  have : IsIso ((Scheme.affineOpenCoverOfSpanRangeEqTop s hs).openCover.f i) :=
    isIso_specMap_localizationAway_of_isUnit hi
  infer_instance


/-- For any nontrivial commutative ring `R`, the affine line `Spec (.of (Polynomial R))` has at
least two distinct prime ideals, witnessed by the preimages of a prime ideal of `R` under
evaluation at `0` and `1`. -/
theorem nontrivial_spec_polynomial (R : Type u) [CommRing R] [Nontrivial R] :
    Nontrivial ↥(Spec (.of (Polynomial R))) := by
  change Nontrivial (PrimeSpectrum (Polynomial R))
  obtain ⟨q⟩ := (inferInstance : Nonempty (PrimeSpectrum R))
  let p₀ : PrimeSpectrum (Polynomial R) := PrimeSpectrum.comap (Polynomial.evalRingHom 0) q
  let p₁ : PrimeSpectrum (Polynomial R) := PrimeSpectrum.comap (Polynomial.evalRingHom 1) q
  refine ⟨⟨p₀, p₁, fun h ↦ ?_⟩⟩
  have hX₀ : (Polynomial.X : Polynomial R) ∈ p₀.asIdeal := by
    change Polynomial.eval 0 (Polynomial.X : Polynomial R) ∈ q.asIdeal
    simp
  have hX₁ : (Polynomial.X : Polynomial R) ∉ p₁.asIdeal := by
    change Polynomial.eval 1 (Polynomial.X : Polynomial R) ∉ q.asIdeal
    simp [q.isPrime.one_notMem]
  exact hX₁ (h ▸ hX₀)

/-- Instance witnessing nontriviality of the underlying topological space of
`Spec (.of (Polynomial R))` for any nontrivial commutative ring `R`. -/
instance instNontrivialSpecPolynomialRing (R : Type u) [CommRing R] [Nontrivial R] :
    Nontrivial ↥(Spec (.of (Polynomial R))) :=
  nontrivial_spec_polynomial R

/-- The two-element family `![1, Polynomial.X]` in `ℚ[X]` generates the unit ideal `⊤`. -/
theorem span_range_one_X_eq_top :
    Ideal.span (Set.range (![1, Polynomial.X] : Fin 2 → Polynomial ℚ)) = ⊤ :=
  Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨0, rfl⟩) isUnit_one

/-- Positive `[Nontrivial]` witness: the principal affine open cover of `Spec (.of (Polynomial ℚ))`
associated to `![1, Polynomial.X]` admits a global section. -/
theorem hasSection_affineOpenCover_one_X_rat :
    (Scheme.affineOpenCoverOfSpanRangeEqTop (R := .of (Polynomial ℚ))
      ![1, Polynomial.X] span_range_one_X_eq_top).openCover.toPreZeroHypercover.HasSection := by
  rw [hasSection_affineOpenCoverOfSpanRangeEqTop_iff]
  exact ⟨0, isUnit_one⟩

/-- The two-element family `![Polynomial.X, 1 - Polynomial.X]` in `ℚ[X]` generates the unit ideal
`⊤`. -/
theorem span_range_X_oneSubX_eq_top :
    Ideal.span (Set.range (![Polynomial.X, 1 - Polynomial.X] : Fin 2 → Polynomial ℚ)) = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  have h₀ : (Polynomial.X : Polynomial ℚ) ∈
      Ideal.span (Set.range (![Polynomial.X, 1 - Polynomial.X] : Fin 2 → Polynomial ℚ)) :=
    Ideal.subset_span ⟨0, rfl⟩
  have h₁ : (1 - Polynomial.X : Polynomial ℚ) ∈
      Ideal.span (Set.range (![Polynomial.X, 1 - Polynomial.X] : Fin 2 → Polynomial ℚ)) :=
    Ideal.subset_span ⟨1, rfl⟩
  simpa using Submodule.add_mem _ h₀ h₁

private lemma not_isUnit_X_polynomial_rat : ¬ IsUnit (Polynomial.X : Polynomial ℚ) := by
  intro h
  have h0 : IsUnit (Polynomial.eval 0 (Polynomial.X : Polynomial ℚ)) :=
    h.map (Polynomial.evalRingHom 0)
  simp at h0

private lemma not_isUnit_one_sub_X_polynomial_rat :
    ¬ IsUnit (1 - Polynomial.X : Polynomial ℚ) := by
  intro h
  have h1 : IsUnit (Polynomial.eval 1 (1 - Polynomial.X : Polynomial ℚ)) :=
    h.map (Polynomial.evalRingHom 1)
  simp at h1

/-- Negative `[Nontrivial]` witness: the two-chart principal affine open cover of
`Spec (.of (Polynomial ℚ))` associated to `![Polynomial.X, 1 - Polynomial.X]` is a genuine
`OpenCover` of a `[Nontrivial]` scheme yet admits no global section. -/
theorem not_hasSection_affineOpenCover_X_oneSubX_rat :
    ¬ (Scheme.affineOpenCoverOfSpanRangeEqTop (R := .of (Polynomial ℚ))
      ![Polynomial.X, 1 - Polynomial.X]
      span_range_X_oneSubX_eq_top).openCover.toPreZeroHypercover.HasSection := by
  rw [hasSection_affineOpenCoverOfSpanRangeEqTop_iff]
  rintro ⟨i, hi⟩
  fin_cases i
  · exact not_isUnit_X_polynomial_rat hi
  · exact not_isUnit_one_sub_X_polynomial_rat hi

/-- Strict refinement asymmetry witness on `OpenCover (Spec (.of (Polynomial ℚ)))`: the non-split
open cover `![X, 1 - X]` refines the split open cover `![1, X]`, whereas `![1, X]` does not refine
`![X, 1 - X]`. -/
theorem refines_and_not_refines_affineOpenCover_polynomial_rat :
    let 𝒰 := (Scheme.affineOpenCoverOfSpanRangeEqTop (R := .of (Polynomial ℚ))
      ![1, Polynomial.X] span_range_one_X_eq_top).openCover
    let 𝒱 := (Scheme.affineOpenCoverOfSpanRangeEqTop (R := .of (Polynomial ℚ))
      ![Polynomial.X, 1 - Polynomial.X] span_range_X_oneSubX_eq_top).openCover
    𝒱.toPreZeroHypercover.Refines 𝒰.toPreZeroHypercover ∧
      ¬ 𝒰.toPreZeroHypercover.Refines 𝒱.toPreZeroHypercover := by
  refine ⟨?_, fun href ↦ not_hasSection_affineOpenCover_X_oneSubX_rat
    (hasSection_affineOpenCover_one_X_rat.of_refines href)⟩
  exact (PreZeroHypercover.refines_singleton_id.{0} _).trans
    (PreZeroHypercover.singleton_id_refines_iff.{0}.mpr hasSection_affineOpenCover_one_X_rat)

/-- Combined `[Nontrivial]` non-vacuity and non-tautology witness on `Spec (.of (Polynomial ℚ))`:
the scheme has a nontrivial underlying point space and carries both a Zariski `OpenCover` admitting
a global section and a Zariski `OpenCover` admitting no global section. -/
theorem exists_openCover_hasSection_and_not_hasSection_spec_polynomial_rat :
    Nontrivial ↥(Spec (.of (Polynomial ℚ))) ∧
      (∃ 𝒰 : Scheme.OpenCover.{0} (Spec (.of (Polynomial ℚ))),
        𝒰.toPreZeroHypercover.HasSection) ∧
      (∃ 𝒱 : Scheme.OpenCover.{0} (Spec (.of (Polynomial ℚ))),
        ¬ 𝒱.toPreZeroHypercover.HasSection) :=
  ⟨nontrivial_spec_polynomial ℚ,
   ⟨_, hasSection_affineOpenCover_one_X_rat⟩,
   ⟨_, not_hasSection_affineOpenCover_X_oneSubX_rat⟩⟩


end Scheme

end AlgebraicGeometry
