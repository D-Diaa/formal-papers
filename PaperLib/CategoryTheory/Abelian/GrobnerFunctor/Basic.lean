module

public import PaperLib.CategoryTheory.Abelian.GrobnerFunctor.FreeCopower
public import PaperLib.CategoryTheory.Abelian.LocallyFinite.Transfer
public import PaperLib.Order.UpperLower.NoetherianPoset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Antisymmetrization

import TauCeti.CategoryTheory.Subobject.Image

/-!
# Gröbner Enrichments, Noetherian Free Representations, and Functor-Category Chain Conditions

Formalizes `GrobnerEnrichment`, Noetherianity of free copower representations (`\label{le:free}`),
Birkhoff ideal embeddings (`\label{le:ring}`), Krause's `TFAE` characterizations of locally
Noetherian and locally finite functor categories (`\label{th:repnoeth-general}`,
`\label{th:locfinite}`), and `[Nontrivial]` separation witnesses.

## Main declarations

- `GrobnerEnrichment`, `GrobnerEnrichment.ofDualWellOrder`, `compRightOrderEmbedding`,
  `ofRefinement`, `LinearOrder.exists_tailPivot_of_wellFoundedGT`.
- `tailProj`, `tailImage`, `tailImage_antitone_outMor`, `isNoetherianObject_freeRepFunctor_obj`.
- `lowerSetSubfunctor`, `lowerSetOrderEmbedding`, `posetIdealOrderEmbedding`,
  `ModuleCat.freeRepPosetIdealOrderEmbedding`.
- `isLocallyNoetherianCat_functor_of_isNoetherianPoset`,
  `isLocallyNoetherianAbelian_functor_of_isNoetherianPoset`,
  `isLocallyNoetherianAbelian_functor_tfae`, `isLocallyNoetherianCat_functor_tfae`,
  `isLocallyFiniteCat_functor_of_finite_outMor`, `isLocallyFiniteAbelian_functor_of_finite_outMor`,
  `finite_antisymmetrization_outMor_of_isLocallyFiniteAbelian`,
  `isLocallyFiniteAbelian_functor_tfae`, `isLocallyFiniteCat_functor_tfae`.
- Witnesses: `not_exists_orderEmbedding_posetIdeal_zmod_one`, `isLocallyFiniteCat_fin_two_zmod_two`,
  `isLocallyNoetherianCat_nat_zmod_two`, `not_isLocallyFiniteAbelian_nat_zmod_two`,
  `ParallelNatArrow`, `ChaoticNat`.
-/

@[expose] public section

universe w v u u_c v_c u_b v_b

open CategoryTheory CategoryTheory.Limits Opposite ZeroObject

namespace CategoryTheory.Abelian

/-! ### Gröbner enrichments, Sam–Snowden duality, refinements, and Remark 7.5 -/

section GrobnerEnrichment

/-- A **Gröbner enrichment** on morphisms out of `x : C` equips each hom-type `x ⟶ y` with a
linear order satisfying `(G1)` strict postcomposition monotonicity and `(G2)` `WellFoundedGT`. -/
structure GrobnerEnrichment (C : Type u_c) [Category.{v_c} C] (x : C) where
  /-- Total order on `x ⟶ y` for every target object `y : C`. -/
  homOrder : ∀ y : C, LinearOrder (x ⟶ y)
  /-- **(G1)** Strict monotonicity under postcomposition: `φ < ψ → φ ≫ ω < ψ ≫ ω`. -/
  strictMono_comp_right' : ∀ {y z : C} {φ ψ : x ⟶ y} (ω : y ⟶ z),
    @LT.lt (x ⟶ y) (homOrder y).toLT φ ψ →
      @LT.lt (x ⟶ z) (homOrder z).toLT (φ ≫ ω) (ψ ≫ ω)
  /-- **(G2)** Every nonempty subset of `x ⟶ y` admits a maximal element (`WellFoundedGT`). -/
  wellFoundedGT' : ∀ y : C, @WellFoundedGT (x ⟶ y) (homOrder y).toLT

namespace GrobnerEnrichment

variable {C : Type u_c} [Category.{v_c} C] {x : C} (G : GrobnerEnrichment C x)

/-- The non-strict Gröbner order `φ ≼ ψ` on `x ⟶ y`. -/
def le {y : C} (φ ψ : x ⟶ y) : Prop := @LE.le (x ⟶ y) (G.homOrder y).toLE φ ψ

/-- The strict Gröbner order `φ ≺ ψ` on `x ⟶ y`. -/
def lt {y : C} (φ ψ : x ⟶ y) : Prop := @LT.lt (x ⟶ y) (G.homOrder y).toLT φ ψ

lemma le_def {y : C} (φ ψ : x ⟶ y) : G.le φ ψ ↔ @LE.le (x ⟶ y) (G.homOrder y).toLE φ ψ := Iff.rfl

lemma lt_def {y : C} (φ ψ : x ⟶ y) : G.lt φ ψ ↔ @LT.lt (x ⟶ y) (G.homOrder y).toLT φ ψ := Iff.rfl

theorem le_refl {y : C} (φ : x ⟶ y) : G.le φ φ := (G.homOrder y).le_refl φ

theorem le_trans {y : C} {φ ψ θ : x ⟶ y} (h₁ : G.le φ ψ) (h₂ : G.le ψ θ) : G.le φ θ :=
  (G.homOrder y).le_trans _ _ _ h₁ h₂

theorem le_antisymm {y : C} {φ ψ : x ⟶ y} (h₁ : G.le φ ψ) (h₂ : G.le ψ φ) : φ = ψ :=
  (G.homOrder y).le_antisymm _ _ h₁ h₂

theorem le_total {y : C} (φ ψ : x ⟶ y) : G.le φ ψ ∨ G.le ψ φ := (G.homOrder y).le_total φ ψ

theorem le_of_lt {y : C} {φ ψ : x ⟶ y} (h : G.lt φ ψ) : G.le φ ψ :=
  let _ := G.homOrder y; _root_.le_of_lt h

theorem lt_iff_le_not_ge {y : C} {φ ψ : x ⟶ y} : G.lt φ ψ ↔ G.le φ ψ ∧ ¬ G.le ψ φ :=
  (G.homOrder y).lt_iff_le_not_ge _ _

theorem lt_of_le_of_ne {y : C} {φ ψ : x ⟶ y} (h₁ : G.le φ ψ) (h₂ : φ ≠ ψ) : G.lt φ ψ :=
  let _ := G.homOrder y; _root_.lt_of_le_of_ne h₁ h₂

theorem strictMono_comp_right {y z : C} (ω : y ⟶ z) :
    @StrictMono (x ⟶ y) (x ⟶ z) (G.homOrder y).toPreorder (G.homOrder z).toPreorder (· ≫ ω) :=
  fun _ _ h ↦ G.strictMono_comp_right' ω h

theorem monotone_comp_right {y z : C} (ω : y ⟶ z) :
    @Monotone (x ⟶ y) (x ⟶ z) (G.homOrder y).toPreorder (G.homOrder z).toPreorder (· ≫ ω) :=
  let _ := G.homOrder y; let _ := G.homOrder z; (G.strictMono_comp_right ω).monotone

theorem eq_of_comp_eq (G : GrobnerEnrichment C x) {y z : C} {φ ψ : x ⟶ y} (ω : y ⟶ z)
    (h : φ ≫ ω = ψ ≫ ω) : φ = ψ :=
  let _ := G.homOrder y; let _ := G.homOrder z; (G.strictMono_comp_right ω).injective h

theorem wellFoundedGT (y : C) : @WellFoundedGT (x ⟶ y) (G.homOrder y).toLT := G.wellFoundedGT' y

theorem exists_greatest {y : C} {s : Set (x ⟶ y)} (hs : s.Nonempty) :
    ∃ φ ∈ s, ∀ ψ ∈ s, G.le ψ φ := by
  let _ := G.homOrder y; have := G.wellFoundedGT y
  obtain ⟨φ, hφ, hmax⟩ := exists_maximal_of_wellFoundedGT (· ∈ s) hs
  exact ⟨φ, hφ, fun ψ hψ ↦ (G.le_total ψ φ).elim id fun h ↦ hmax hψ h⟩

/-- The closed tail `{ψ : x ⟶ y | G.le φ ψ}` of `φ : x ⟶ y`. -/
def tail {y : C} (φ : x ⟶ y) : Set (x ⟶ y) := {ψ : x ⟶ y | G.le φ ψ}

/-- The strict tail `{ψ : x ⟶ y | G.lt φ ψ}` of `φ : x ⟶ y`. -/
def strictTail {y : C} (φ : x ⟶ y) : Set (x ⟶ y) := {ψ : x ⟶ y | G.lt φ ψ}

@[simp, grind =] theorem mem_tail_iff {y : C} {φ ψ : x ⟶ y} : ψ ∈ G.tail φ ↔ G.le φ ψ := Iff.rfl

@[simp, grind =] theorem mem_strictTail_iff {y : C} {φ ψ : x ⟶ y} :
    ψ ∈ G.strictTail φ ↔ G.lt φ ψ := Iff.rfl

theorem self_mem_tail {y : C} (φ : x ⟶ y) : φ ∈ G.tail φ := G.le_refl φ

theorem tail_subset_tail {y : C} {φ ψ : x ⟶ y} (h : G.le φ ψ) : G.tail ψ ⊆ G.tail φ :=
  fun _ hθ ↦ G.le_trans h hθ

theorem strictTail_subset_tail {y : C} (φ : x ⟶ y) : G.strictTail φ ⊆ G.tail φ :=
  fun _ hψ ↦ G.le_of_lt hψ

theorem strictTail_eq_biUnion_tail {y : C} (φ : x ⟶ y) :
    G.strictTail φ = ⋃ ψ ∈ G.strictTail φ, G.tail ψ := by
  ext θ; simp only [Set.mem_iUnion, exists_prop]
  exact ⟨fun hθ ↦ ⟨θ, hθ, G.self_mem_tail θ⟩, fun ⟨ψ, hψ, hθ⟩ ↦ G.lt_iff_le_not_ge.mpr
    ⟨G.le_trans (G.le_of_lt hψ) hθ, fun hle ↦ (G.lt_iff_le_not_ge.mp hψ).2 (G.le_trans hθ hle)⟩⟩

/-- **Sam–Snowden duality (Remark 7.2)**: dualizing a well-ordered linear enrichment yields a
`GrobnerEnrichment`. -/
def ofDualWellOrder (ord : ∀ y : C, LinearOrder (x ⟶ y))
    (hmono : ∀ {y z : C} {φ ψ : x ⟶ y} (ω : y ⟶ z),
      @LT.lt (x ⟶ y) (ord y).toLT φ ψ → @LT.lt (x ⟶ z) (ord z).toLT (φ ≫ ω) (ψ ≫ ω))
    (hwf : ∀ y : C, @WellFoundedLT (x ⟶ y) (ord y).toLT) : GrobnerEnrichment C x where
  homOrder y := @OrderDual.instLinearOrder (x ⟶ y) (ord y)
  strictMono_comp_right' {_ _ _ _} ω h := hmono ω h
  wellFoundedGT' y := by let _ := ord y; have := hwf y; infer_instance

/-- Opposite of a `GrobnerEnrichment` yields `WellFoundedLT` on `(x ⟶ y)ᵒᵈ`. -/
theorem wellFoundedLT_dual (y : C) :
    @WellFoundedLT (x ⟶ y)ᵒᵈ (@OrderDual.instLinearOrder (x ⟶ y) (G.homOrder y)).toLT :=
  let _ := G.homOrder y; have := G.wellFoundedGT y; inferInstance

/-- Poset-enriched postcomposition order embedding `compRightOrderEmbedding` (Remark 7.3). -/
def compRightOrderEmbedding {y z : C} (ω : y ⟶ z) :
    @OrderEmbedding (x ⟶ y) (x ⟶ z) (G.homOrder y).toLE (G.homOrder z).toLE :=
  let _ := G.homOrder y; let _ := G.homOrder z
  OrderEmbedding.ofStrictMono (· ≫ ω) (G.strictMono_comp_right ω)

@[simp, grind =] theorem compRightOrderEmbedding_apply {y z : C} (ω : y ⟶ z) (φ : x ⟶ y) :
    G.compRightOrderEmbedding ω φ = φ ≫ ω := rfl

@[simp] theorem compRightOrderEmbedding_id (y : C) :
    G.compRightOrderEmbedding (𝟙 y) =
      @RelEmbedding.refl (x ⟶ y) (@LE.le (x ⟶ y) (G.homOrder y).toLE) := by ext φ; simp

theorem compRightOrderEmbedding_comp {y z w : C} (ω₁ : y ⟶ z) (ω₂ : z ⟶ w) :
    G.compRightOrderEmbedding (ω₁ ≫ ω₂) = @RelEmbedding.trans (x ⟶ y) (x ⟶ z) (x ⟶ w)
      (@LE.le (x ⟶ y) (G.homOrder y).toLE) (@LE.le (x ⟶ z) (G.homOrder z).toLE)
      (@LE.le (x ⟶ w) (G.homOrder w).toLE)
      (G.compRightOrderEmbedding ω₁) (G.compRightOrderEmbedding ω₂) := by ext φ; simp

/-- **Refinement criterion (Remark 7.4)**: refining left-divisibility on Noetherian `OutMor C x`
with `(G1)` yields `(G2)` (`WellFoundedGT (x ⟶ y)`) automatically. -/
def ofRefinement [Order.IsNoetherianPoset (OutMor C x)]
    (ord : ∀ y : C, LinearOrder (x ⟶ y))
    (hmono : ∀ {y z : C} {φ ψ : x ⟶ y} (ω : y ⟶ z),
      @LT.lt (x ⟶ y) (ord y).toLT φ ψ → @LT.lt (x ⟶ z) (ord z).toLT (φ ≫ ω) (ψ ≫ ω))
    (href : ∀ {y : C} {φ ψ : x ⟶ y},
      OutMor.mk y φ ≤ OutMor.mk y ψ → @LE.le (x ⟶ y) (ord y).toLE φ ψ) :
    GrobnerEnrichment C x where
  homOrder := ord
  strictMono_comp_right' := hmono
  wellFoundedGT' y := by
    let inst₁ : Preorder (x ⟶ y) := Preorder.lift (OutMor.mk y)
    have emb : @OrderEmbedding (x ⟶ y) (OutMor C x) inst₁.toLE OutMor.instPreorder.toLE :=
      { toFun := OutMor.mk y, inj' _ _ h := by cases h; rfl, map_rel_iff' := Iff.rfl }
    exact Order.IsNoetherianPoset.wellFoundedGT_of_le_imp inst₁ (ord y).toPreorder
      (fun _ _ h ↦ href h)
      (@OrderEmbedding.isNoetherianPoset _ _ inst₁ OutMor.instPreorder inferInstance emb)

end GrobnerEnrichment

/-- **Relaxed pivot criterion (Remark 7.5)**: for nonempty `L` with `WellFoundedGT L` and nonempty
`𝒳 : Set (Set L)` closed under subsets and directed unions with `Set.univ ∉ 𝒳`, there exists
`φ : L` with `{ψ | φ < ψ} ∈ 𝒳` and `{ψ | φ ≤ ψ} ∉ 𝒳`. -/
theorem _root_.LinearOrder.exists_tailPivot_of_wellFoundedGT {L : Type*} [LinearOrder L]
    [Nonempty L] [WellFoundedGT L] (𝒳 : Set (Set L)) (h𝒳_ne : 𝒳.Nonempty)
    (hsub : ∀ {s t : Set L}, s ⊆ t → t ∈ 𝒳 → s ∈ 𝒳)
    (hdir : ∀ {𝒞 : Set (Set L)}, 𝒞.Nonempty → DirectedOn (· ⊆ ·) 𝒞 → 𝒞 ⊆ 𝒳 → ⋃₀ 𝒞 ∈ 𝒳)
    (huniv : Set.univ ∉ 𝒳) : ∃ φ : L, {ψ : L | φ < ψ} ∈ 𝒳 ∧ {ψ : L | φ ≤ ψ} ∉ 𝒳 := by
  let S : Set L := {φ | {ψ : L | φ ≤ ψ} ∉ 𝒳}
  have hdir_ici (A : Set L) : DirectedOn (· ⊆ ·) (Set.range fun a : A ↦ {θ : L | a.1 ≤ θ}) := by
    rintro _ ⟨a₁, rfl⟩ _ ⟨a₂, rfl⟩; rcases le_total a₁.1 a₂.1 with h | h
    · exact ⟨_, ⟨a₁, rfl⟩, Set.Subset.rfl, fun _ h₂ ↦ h.trans h₂⟩
    · exact ⟨_, ⟨a₂, rfl⟩, fun _ h₁ ↦ h.trans h₁, Set.Subset.rfl⟩
  have hS_ne : S.Nonempty := by
    by_contra! hS_empty
    have hunion : ⋃₀ (Set.range fun a : (Set.univ : Set L) ↦ {ψ : L | a.1 ≤ ψ}) = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun ψ ↦ ⟨_, ⟨⟨ψ, trivial⟩, rfl⟩, le_rfl⟩
    exact huniv (hunion ▸ hdir (Set.range_nonempty _) (hdir_ici Set.univ) (by
      rintro _ ⟨a, rfl⟩; exact by_contra fun hnot ↦
        by have hmem : a.1 ∈ S := hnot; rw [hS_empty] at hmem; exact hmem))
  obtain ⟨φ, hφ_mem, hφ_max⟩ := exists_maximal_of_wellFoundedGT (· ∈ S) hS_ne
  refine ⟨φ, ?_, hφ_mem⟩
  by_cases hgt : ∃ ψ : L, φ < ψ
  · let A : Set L := {ψ | φ < ψ}
    have heq : ⋃₀ (Set.range fun a : A ↦ {θ : L | a.1 ≤ θ}) = {θ : L | φ < θ} := by
      ext θ; simp only [Set.mem_sUnion, Set.mem_range, Subtype.exists, exists_prop,
        Set.mem_ofPred_eq, exists_exists_and_eq_and, A]
      exact ⟨fun ⟨ψ, hφψ, hψθ⟩ ↦ lt_of_lt_of_le hφψ hψθ, fun hφθ ↦ ⟨θ, hφθ, le_rfl⟩⟩
    exact heq ▸ hdir (let ⟨ψ, hψ⟩ := hgt; ⟨_, ⟨⟨ψ, hψ⟩, rfl⟩⟩) (hdir_ici A)
      (by rintro _ ⟨⟨ψ, hψ⟩, rfl⟩; exact by_contra fun hnot ↦ not_le_of_gt hψ (hφ_max hnot hψ.le))
  · obtain ⟨t, ht⟩ := h𝒳_ne
    exact (Set.eq_empty_of_forall_notMem fun ψ hψ ↦ hgt ⟨ψ, hψ⟩ : {ψ | φ < ψ} = ∅) ▸
      hsub (Set.empty_subset t) ht

/-- Specialization of `LinearOrder.exists_tailPivot_of_wellFoundedGT` to `G.homOrder y`. -/
theorem GrobnerEnrichment.exists_tailPivot {C : Type u_c} [Category.{v_c} C] {x : C}
    (G : GrobnerEnrichment C x) {y : C} [Nonempty (x ⟶ y)] (𝒳 : Set (Set (x ⟶ y)))
    (h𝒳_ne : 𝒳.Nonempty) (hsub : ∀ {s t : Set (x ⟶ y)}, s ⊆ t → t ∈ 𝒳 → s ∈ 𝒳)
    (hdir : ∀ {𝒞 : Set (Set (x ⟶ y))}, 𝒞.Nonempty → DirectedOn (· ⊆ ·) 𝒞 → 𝒞 ⊆ 𝒳 → ⋃₀ 𝒞 ∈ 𝒳)
    (huniv : Set.univ ∉ 𝒳) : ∃ φ : x ⟶ y, G.strictTail φ ∈ 𝒳 ∧ G.tail φ ∉ 𝒳 :=
  let _ := G.homOrder y; have := G.wellFoundedGT y
  LinearOrder.exists_tailPivot_of_wellFoundedGT 𝒳 h𝒳_ne hsub hdir huniv

end GrobnerEnrichment

/-! ### Noetherianity of free copower representations (`le:free`) -/

section FreeNoetherian

variable {C : Type u_c} [Category.{v_c} C] {B : Type u_b} [Category.{v_b} B]
  [Abelian B] [HasCoproducts.{v_c} B]

/-- Canonical isomorphism between `subCoprod M y S` and `∐ (_ : S), M`. -/
noncomputable def subCoprodIso {x : C} (M : B) (y : C) (S : Set (x ⟶ y)) :
    ((subCoprod M y S : Subobject _) : B) ≅ (∐ fun (_ : S) ↦ M) :=
  Subobject.underlyingIso (coprodInclSubobj M y S)

theorem subCoprodIso_hom_comp {x : C} (M : B) (y : C) (S : Set (x ⟶ y)) :
    (subCoprodIso M y S).hom ≫ coprodInclSubobj M y S = (subCoprod M y S).arrow :=
  Subobject.underlyingIso_hom_comp_eq_mk _

@[reassoc]
theorem subCoprodIso_inv_comp {x : C} (M : B) (y : C) (S : Set (x ⟶ y)) :
    (subCoprodIso M y S).inv ≫ (subCoprod M y S).arrow = coprodInclSubobj M y S :=
  Subobject.underlyingIso_arrow _

/-- Canonical projection from the `G.tail φ`-copower subobject onto `M`. -/
noncomputable def tailProj {x : C} (G : GrobnerEnrichment C x) (M : B) {y : C} (φ : x ⟶ y) :
    ((subCoprod M y (G.tail φ) : Subobject _) : B) ⟶ M := by
  classical
  exact (subCoprodIso M y (G.tail φ)).hom ≫
    Sigma.desc fun ψ : G.tail φ ↦ if ψ.1 = φ then 𝟙 M else 0

/-- Inclusion from the strict-tail copower subobject into the closed-tail copower subobject. -/
noncomputable def strictTailToTail {x : C} (G : GrobnerEnrichment C x) (M : B) {y : C}
    (φ : x ⟶ y) :
    ((subCoprod M y (G.strictTail φ) : Subobject _) : B) ⟶
      ((subCoprod M y (G.tail φ) : Subobject _) : B) :=
  Subobject.ofLE (subCoprod M y (G.strictTail φ)) (subCoprod M y (G.tail φ))
    (subCoprod_mono M y (G.strictTail_subset_tail φ))

instance instMonoStrictTailToTail {x : C} (G : GrobnerEnrichment C x) (M : B) {y : C} (φ : x ⟶ y) :
    Mono (strictTailToTail G M φ) := inferInstanceAs (Mono (Subobject.ofLE _ _ _))

private lemma strictTailToTail_comp_eT {x : C} (G : GrobnerEnrichment C x) (M : B) {y : C}
    (φ : x ⟶ y) : strictTailToTail G M φ ≫ (subCoprodIso M y (G.tail φ)).hom =
      (subCoprodIso M y (G.strictTail φ)).hom ≫ Sigma.desc fun ψ : G.strictTail φ ↦
        Sigma.ι (fun _ : G.tail φ ↦ M) ⟨ψ.1, G.le_of_lt ψ.2⟩ := by
  rw [← cancel_mono (coprodInclSubobj M y (G.tail φ)), Category.assoc, Category.assoc,
    subCoprodIso_hom_comp, strictTailToTail, Subobject.ofLE_arrow, ← subCoprodIso_hom_comp]
  congr 1; exact (Sigma.hom_ext _ _ fun _ ↦ by
    rw [Sigma.ι_comp_desc_assoc, ι_comp_coprodInclSubobj, ι_comp_coprodInclSubobj]).symm

theorem strictTailToTail_comp_tailProj {x : C} (G : GrobnerEnrichment C x) (M : B) {y : C}
    (φ : x ⟶ y) : strictTailToTail G M φ ≫ tailProj G M φ = 0 := by
  classical
  dsimp only [tailProj]; rw [← Category.assoc, strictTailToTail_comp_eT, Category.assoc]
  rw [show (Sigma.desc fun ψ : G.strictTail φ ↦
      Sigma.ι (fun _ : G.tail φ ↦ M) ⟨ψ.1, G.le_of_lt ψ.2⟩) ≫
      Sigma.desc (fun ψ : G.tail φ ↦ if ψ.1 = φ then 𝟙 M else 0) = 0 from
    Sigma.hom_ext _ _ fun ψ ↦ by
      have hne : ψ.1 ≠ φ := fun h ↦ (G.lt_iff_le_not_ge.mp ψ.2).2 (by rw [h]; exact G.le_refl φ)
      simp [hne], comp_zero]

theorem shortExact_strictTail_tailProj {x : C} (G : GrobnerEnrichment C x) (M : B) {y : C}
    (φ : x ⟶ y) :
    (ShortComplex.mk (strictTailToTail G M φ) (tailProj G M φ)
      (strictTailToTail_comp_tailProj G M φ)).ShortExact := by
  classical
  let kRaw : (∐ fun (_ : G.strictTail φ) ↦ M) ⟶ (∐ fun (_ : G.tail φ) ↦ M) :=
    Sigma.desc fun ψ : G.strictTail φ ↦ Sigma.ι (fun _ : G.tail φ ↦ M) ⟨ψ.1, G.le_of_lt ψ.2⟩
  let rRaw : (∐ fun (_ : G.tail φ) ↦ M) ⟶ (∐ fun (_ : G.strictTail φ) ↦ M) :=
    Sigma.desc fun ψ : G.tail φ ↦ if h : ψ.1 = φ then 0 else
      Sigma.ι (fun _ : G.strictTail φ ↦ M) ⟨ψ.1, G.lt_of_le_of_ne ψ.2 (Ne.symm h)⟩
  let sRaw := Sigma.ι (fun _ : G.tail φ ↦ M) ⟨φ, G.self_mem_tail φ⟩
  let pRaw : (∐ fun (_ : G.tail φ) ↦ M) ⟶ M :=
    Sigma.desc fun ψ : G.tail φ ↦ if ψ.1 = φ then 𝟙 M else 0
  let eK := subCoprodIso M y (G.strictTail φ); let eT := subCoprodIso M y (G.tail φ)
  have hcomm : strictTailToTail G M φ ≫ eT.hom = eK.hom ≫ kRaw := strictTailToTail_comp_eT G M φ
  have hkr : kRaw ≫ rRaw = 𝟙 _ := Sigma.hom_ext _ _ fun ψ ↦ by
    have hne : ψ.1 ≠ φ := fun h ↦ (G.lt_iff_le_not_ge.mp ψ.2).2 (by rw [h]; exact G.le_refl φ)
    simp [kRaw, rRaw, hne]
  have hsum : rRaw ≫ kRaw + pRaw ≫ sRaw = 𝟙 _ := Sigma.hom_ext _ _ fun ψ ↦ by
    by_cases h : ψ.1 = φ
    · have hsub : ψ = ⟨φ, G.self_mem_tail φ⟩ := Subtype.ext h; subst hsub; simp [rRaw, pRaw, sRaw]
    · simp [rRaw, kRaw, pRaw, h]
  have hcomm' : eK.inv ≫ strictTailToTail G M φ = kRaw ≫ eT.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]; exact hcomm
  let spl : (ShortComplex.mk (strictTailToTail G M φ) (tailProj G M φ)
      (strictTailToTail_comp_tailProj G M φ)).Splitting :=
    { r := eT.hom ≫ rRaw ≫ eK.inv, s := sRaw ≫ eT.inv
      f_r := by
        dsimp
        calc strictTailToTail G M φ ≫ (eT.hom ≫ rRaw ≫ eK.inv)
            = (strictTailToTail G M φ ≫ eT.hom) ≫ (rRaw ≫ eK.inv) := (Category.assoc _ _ _).symm
          _ = eK.hom ≫ (kRaw ≫ rRaw) ≫ eK.inv := by rw [hcomm]; simp only [Category.assoc]
          _ = 𝟙 _ := by rw [hkr, Category.id_comp, Iso.hom_inv_id]
      s_g := by
        dsimp [tailProj, eT]
        calc (sRaw ≫ (subCoprodIso M y (G.tail φ)).inv) ≫ (subCoprodIso M y (G.tail φ)).hom ≫ pRaw
            = sRaw ≫ ((subCoprodIso M y (G.tail φ)).inv ≫ (subCoprodIso M y (G.tail φ)).hom) ≫
                pRaw := by simp only [Category.assoc]
          _ = 𝟙 M := by rw [Iso.inv_hom_id, Category.id_comp]; simp [sRaw, pRaw]
      id := by
        dsimp
        calc (eT.hom ≫ rRaw ≫ eK.inv) ≫ strictTailToTail G M φ + tailProj G M φ ≫ (sRaw ≫ eT.inv)
            = eT.hom ≫ (rRaw ≫ kRaw + pRaw ≫ sRaw) ≫ eT.inv := by
                simp only [tailProj, Preadditive.add_comp, Preadditive.comp_add,
                  Category.assoc, hcomm']; rfl
          _ = 𝟙 _ := by rw [hsum, Category.id_comp, Iso.hom_inv_id] }
  exact ShortComplex.ShortExact.mk' spl.exact spl.mono_f spl.epi_g

theorem kernelSubobject_tailProj {x : C} (G : GrobnerEnrichment C x) (M : B) {y : C} (φ : x ⟶ y) :
    kernelSubobject (tailProj G M φ) = Subobject.mk (strictTailToTail G M φ) := by
  have hS := shortExact_strictTail_tailProj G M φ
  exact le_antisymm
    (Subobject.le_mk_of_comm (hS.fIsKernel.lift (KernelFork.ofι
      (kernelSubobject (tailProj G M φ)).arrow (kernelSubobject_arrow_comp _)))
      (hS.fIsKernel.fac _ WalkingParallelPair.zero))
    (Subobject.mk_le_of_comm ((kernelSubobject (tailProj G M φ)).factorThru (strictTailToTail G M φ)
      (kernelSubobject_factors _ _ (strictTailToTail_comp_tailProj G M φ)))
      (Subobject.factorThru_arrow _ _ _))

/-- Pullback of `Subobject.eval _ y U` along the `G.tail φ`-copower inclusion. -/
noncomputable def tailSubobj {x : C} (G : GrobnerEnrichment C x) (M : B) {y : C}
    (U : Subobject ((freeRepFunctor C B x).obj M)) (φ : x ⟶ y) :
    Subobject ((subCoprod M y (G.tail φ) : Subobject _) : B) :=
  (Subobject.pullback (subCoprod M y (G.tail φ)).arrow).obj
    (Subobject.eval ((freeRepFunctor C B x).obj M) y U)

/-- Projected image `tailImage G M U φ : Subobject M` of `U(y) ∩ M[G.tail φ]` under `tailProj`. -/
noncomputable def tailImage {x : C} (G : GrobnerEnrichment C x) (M : B) {y : C}
    (U : Subobject ((freeRepFunctor C B x).obj M)) (φ : x ⟶ y) : Subobject M :=
  imageSubobject ((tailSubobj G M U φ).arrow ≫ tailProj G M φ)

theorem tailImage_mono_subobject {x : C} (G : GrobnerEnrichment C x) (M : B) {y : C}
    {U V : Subobject ((freeRepFunctor C B x).obj M)} (h : U ≤ V) (φ : x ⟶ y) :
    tailImage G M U φ ≤ tailImage G M V φ := by
  have hsub : tailSubobj G M U φ ≤ tailSubobj G M V φ :=
    (Subobject.pullback _).monotone ((Subobject.eval _ y).monotone h)
  simpa only [tailImage, Subobject.ofLE_arrow_assoc] using
    imageSubobject_comp_le (Subobject.ofLE _ _ hsub) ((tailSubobj G M V φ).arrow ≫ tailProj G M φ)

/-- Left-divisibility monotonicity (`\label{eq:compos}`): if `OutMor.mk y φ ≤ OutMor.mk z ψ` in
`OutMor C x`, then `tailImage G M U ψ ≤ tailImage G M U φ`. -/
theorem tailImage_antitone_outMor {x : C} (G : GrobnerEnrichment C x) (M : B)
    (U : Subobject ((freeRepFunctor C B x).obj M)) {y z : C} {φ : x ⟶ y} {ψ : x ⟶ z}
    (hdiv : OutMor.mk y φ ≤ OutMor.mk z ψ) : tailImage G M U ψ ≤ tailImage G M U φ := by
  classical
  obtain ⟨χ, hχ⟩ := OutMor.le_iff.mp hdiv; dsimp at hχ
  let F := (freeRepFunctor C B x).obj M
  have hmem : ∀ θ ∈ G.tail ψ, θ ≫ χ ∈ G.tail φ := fun θ hθ ↦ by
    have hle : G.le (ψ ≫ χ) (θ ≫ χ) := (G.monotone_comp_right χ) hθ; rwa [hχ] at hle
  have huniq : ∀ θ ∈ G.tail ψ, θ ≫ χ = φ ↔ θ = ψ := fun θ _ ↦
    ⟨fun heq ↦ G.eq_of_comp_eq χ (heq.trans hχ.symm), fun heq ↦ heq ▸ hχ⟩
  let eψ := subCoprodIso M z (G.tail ψ); let eφ := subCoprodIso M y (G.tail φ)
  let fRaw : (∐ fun (_ : G.tail ψ) ↦ M) ⟶ (∐ fun (_ : G.tail φ) ↦ M) :=
    Sigma.desc fun θ : G.tail ψ ↦ Sigma.ι (fun _ : G.tail φ ↦ M) ⟨θ.1 ≫ χ, hmem θ.1 θ.2⟩
  let fTail := eψ.hom ≫ fRaw ≫ eφ.inv
  have hfTail_arrow : fTail ≫ (subCoprod M y (G.tail φ)).arrow =
      (subCoprod M z (G.tail ψ)).arrow ≫ F.map χ := by
    rw [Category.assoc, Category.assoc, subCoprodIso_inv_comp, ← Category.assoc,
      ← cancel_epi eψ.inv, Category.assoc, Iso.inv_hom_id_assoc, subCoprodIso_inv_comp_assoc]
    exact Sigma.hom_ext _ _ fun θ ↦ by
      dsimp only [fRaw, F]
      rw [Sigma.ι_comp_desc_assoc, ι_comp_coprodInclSubobj, ← Category.assoc,
        ι_comp_coprodInclSubobj, freeRepIncl_naturality]
  have hfTail_proj : fTail ≫ tailProj G M φ = tailProj G M ψ := by
    dsimp only [fTail, tailProj]; rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
      ← Category.assoc, ← cancel_epi eψ.inv, Iso.inv_hom_id_assoc, ← Category.assoc eψ.inv,
      Iso.inv_hom_id_assoc]
    exact Sigma.hom_ext _ _ fun θ ↦ by simp [fRaw, huniq θ.1 θ.2]
  have hU_pull :
      Subobject.eval F z U ≤ (Subobject.pullback (F.map χ)).obj (Subobject.eval F y U) := by
    refine Subobject.le_pullback_of_comm (F.map χ) ((Subobject.underlyingIso (U.arrow.app z)).hom ≫
      (U : C ⥤ B).map χ ≫ (Subobject.underlyingIso (U.arrow.app y)).inv) ?_
    dsimp only [Subobject.eval_apply]; rw [Category.assoc, Category.assoc,
      Subobject.underlyingIso_arrow, U.arrow.naturality χ, ← Category.assoc,
      Subobject.underlyingIso_hom_comp_eq_mk]
  let g : (tailSubobj G M U ψ : B) ⟶ (tailSubobj G M U φ : B) :=
    (Subobject.isPullback (subCoprod M y (G.tail φ)).arrow (Subobject.eval F y U)).lift
      (Subobject.pullbackπ (subCoprod M z (G.tail ψ)).arrow (Subobject.eval F z U) ≫
        Subobject.ofLE _ _ hU_pull ≫ Subobject.pullbackπ (F.map χ) (Subobject.eval F y U))
      ((tailSubobj G M U ψ).arrow ≫ fTail) (by
        dsimp only [tailSubobj, F]; rw [Category.assoc, Category.assoc,
          (Subobject.isPullback (F.map χ) _).w, Subobject.ofLE_arrow_assoc,
          (Subobject.isPullback _ (Subobject.eval F z U)).w_assoc, Category.assoc, hfTail_arrow])
  have hg : g ≫ (tailSubobj G M U φ).arrow = (tailSubobj G M U ψ).arrow ≫ fTail :=
    (Subobject.isPullback (subCoprod M y (G.tail φ)).arrow (Subobject.eval F y U)).lift_snd _ _ _
  have hcomp : g ≫ ((tailSubobj G M U φ).arrow ≫ tailProj G M φ) =
      (tailSubobj G M U ψ).arrow ≫ tailProj G M ψ := by
    rw [← Category.assoc, hg, Category.assoc, hfTail_proj]
  simpa only [tailImage, hcomp] using
    imageSubobject_comp_le g ((tailSubobj G M U φ).arrow ≫ tailProj G M φ)

private lemma inf_eq_of_forall_tail_inf_eq [HasSubobjectAB5 B] {x : C} (G : GrobnerEnrichment C x)
    (M : B) {y : C} {T : Set (x ⟶ y)} (hT : T.Nonempty) {S₀ : Set (x ⟶ y)}
    (hS₀ : S₀ = ⋃ ψ ∈ T, G.tail ψ) (U V : Subobject (((freeRepFunctor C B x).obj M).obj y))
    (hUV : ∀ ψ ∈ T, subCoprod M y (G.tail ψ) ⊓ U = subCoprod M y (G.tail ψ) ⊓ V) :
    subCoprod M y S₀ ⊓ U = subCoprod M y S₀ ⊓ V := by
  let 𝒞 : Set (Set (x ⟶ y)) := (fun ψ : x ⟶ y ↦ G.tail ψ) '' T
  have hlub : IsLUB (subCoprod M y '' 𝒞) (subCoprod M y S₀) :=
    (by rw [hS₀]; ext θ; simp [𝒞] : ⋃₀ 𝒞 = S₀) ▸ isLUB_subCoprod_sUnion M y 𝒞
  have hdir : DirectedOn (· ≤ ·) (subCoprod M y '' 𝒞) := by
    rintro _ ⟨_, ⟨ψ₁, h₁, rfl⟩, rfl⟩ _ ⟨_, ⟨ψ₂, h₂, rfl⟩, rfl⟩
    rcases G.le_total ψ₁ ψ₂ with h | h
    · exact ⟨subCoprod M y (G.tail ψ₁), ⟨_, ⟨ψ₁, h₁, rfl⟩, rfl⟩, le_rfl,
        subCoprod_mono M y (G.tail_subset_tail h)⟩
    · exact ⟨subCoprod M y (G.tail ψ₂), ⟨_, ⟨ψ₂, h₂, rfl⟩, rfl⟩,
        subCoprod_mono M y (G.tail_subset_tail h), le_rfl⟩
  have heq : (· ⊓ U) '' (subCoprod M y '' 𝒞) = (· ⊓ V) '' (subCoprod M y '' 𝒞) := by
    ext W; simp only [Set.mem_image, exists_exists_and_eq_and]
    exact ⟨fun ⟨_, ⟨ψ, hψ, rfl⟩, h⟩ ↦ ⟨G.tail ψ, ⟨ψ, hψ, rfl⟩, (hUV ψ hψ).symm.trans h⟩,
      fun ⟨_, ⟨ψ, hψ, rfl⟩, h⟩ ↦ ⟨G.tail ψ, ⟨ψ, hψ, rfl⟩, (hUV ψ hψ).trans h⟩⟩
  exact (heq ▸ HasSubobjectAB5.isLUB_inf ((hT.image _).image _) hdir hlub U).unique
    (HasSubobjectAB5.isLUB_inf ((hT.image _).image _) hdir hlub V)

theorem exists_tailImage_lt_of_lt [HasSubobjectAB5 B] {x : C} (G : GrobnerEnrichment C x)
    (M : B) {U V : Subobject ((freeRepFunctor C B x).obj M)} (hUV : U < V) :
    ∃ p : OutMor C x, tailImage G M U p.2 < tailImage G M V p.2 := by
  let F := (freeRepFunctor C B x).obj M
  obtain ⟨y, hy_not⟩ : ∃ y : C, ¬ Subobject.eval F y V ≤ Subobject.eval F y U := by
    by_contra! hle; exact hUV.not_ge ((Subobject.le_iff_eval_le F).mpr hle)
  have hy : Subobject.eval F y U < Subobject.eval F y V :=
    lt_of_le_not_ge ((Subobject.eval F y).monotone hUV.le) hy_not
  have hne_hom : Nonempty (x ⟶ y) := by
    by_contra hnot; have : IsEmpty (x ⟶ y) := not_nonempty_iff.mp hnot
    exact hy.ne (@Subsingleton.elim _ (Subobject.subsingleton_of_isZero
      ((IsZero.iff_id_eq_zero _).mpr (Sigma.hom_ext _ _ fun i ↦ IsEmpty.elim ‹_› i))) _ _)
  let 𝒮 : Set (x ⟶ y) := {φ | subCoprod M y (G.tail φ) ⊓ Subobject.eval F y U ≠
    subCoprod M y (G.tail φ) ⊓ Subobject.eval F y V}
  have h𝒮_ne : 𝒮.Nonempty := by
    by_contra! h𝒮_empty
    have huniv_eq : (Set.univ : Set (x ⟶ y)) = ⋃ ψ ∈ (Set.univ : Set (x ⟶ y)), G.tail ψ :=
      Set.ext fun ψ ↦ ⟨fun _ ↦ Set.mem_biUnion trivial (G.self_mem_tail ψ), fun _ ↦ trivial⟩
    have htop := inf_eq_of_forall_tail_inf_eq G M (Set.univ_nonempty (α := x ⟶ y)) huniv_eq
      (Subobject.eval F y U) (Subobject.eval F y V) fun ψ _ ↦
        not_ne_iff.mp fun hm ↦ by have h' : ψ ∈ 𝒮 := hm; rw [h𝒮_empty] at h'; exact h'
    simp only [subCoprod_univ, top_inf_eq] at htop; exact hy.ne htop
  obtain ⟨φ, hφ_mem, hφ_max⟩ := G.exists_greatest h𝒮_ne
  have hstrict_eq : subCoprod M y (G.strictTail φ) ⊓ Subobject.eval F y U =
      subCoprod M y (G.strictTail φ) ⊓ Subobject.eval F y V := by
    by_cases hst : (G.strictTail φ).Nonempty
    · exact inf_eq_of_forall_tail_inf_eq G M hst (G.strictTail_eq_biUnion_tail φ)
        (Subobject.eval F y U) (Subobject.eval F y V) fun ψ hψ ↦
          not_ne_iff.mp fun hmem ↦ (G.lt_iff_le_not_ge.mp hψ).2 (hφ_max ψ hmem)
    · rw [Set.not_nonempty_iff_eq_empty.mp hst, subCoprod_empty, bot_inf_eq, bot_inf_eq]
  let T := subCoprod M y (G.tail φ)
  have hUV_tail : tailSubobj G M U φ < tailSubobj G M V φ := by
    refine lt_of_le_of_ne ((Subobject.pullback T.arrow).monotone
      ((Subobject.eval F y).monotone hUV.le)) fun heq ↦ hφ_mem ?_
    have hmap := congrArg (Subobject.map T.arrow).obj heq
    dsimp only [tailSubobj] at hmap
    rwa [Subobject.map_pullback_arrow_eq_inf, Subobject.map_pullback_arrow_eq_inf,
      inf_comm (Subobject.eval F y U), inf_comm (Subobject.eval F y V)] at hmap
  have hker_eq : tailSubobj G M U φ ⊓ kernelSubobject (tailProj G M φ) =
      tailSubobj G M V φ ⊓ kernelSubobject (tailProj G M φ) := by
    rw [le_antisymm_iff, ← Subobject.map_le_map_iff T.arrow, ← Subobject.map_le_map_iff T.arrow,
      ← le_antisymm_iff, Subobject.map_arrow_inf, Subobject.map_arrow_inf]
    dsimp only [tailSubobj]
    rw [Subobject.map_pullback_arrow_eq_inf, Subobject.map_pullback_arrow_eq_inf,
      kernelSubobject_tailProj]
    have hmapK : (Subobject.map T.arrow).obj (Subobject.mk (strictTailToTail G M φ)) =
        subCoprod M y (G.strictTail φ) := (Subobject.map_mk _ _).trans <|
      (Subobject.mk_eq_mk_of_comm _ (subCoprod M y (G.strictTail φ)).arrow (Iso.refl _)
        ((Category.id_comp _).trans (Subobject.ofLE_arrow _).symm)).trans (Subobject.mk_arrow _)
    have hST : subCoprod M y (G.strictTail φ) ⊓ T = subCoprod M y (G.strictTail φ) :=
      inf_of_le_left (subCoprod_mono M y (G.strictTail_subset_tail φ))
    rw [hmapK, inf_assoc, inf_comm T, hST, inf_assoc (Subobject.eval F y V), inf_comm T, hST,
      inf_comm (Subobject.eval F y U), inf_comm (Subobject.eval F y V)]
    exact hstrict_eq
  refine ⟨⟨y, φ⟩, lt_of_le_of_ne (tailImage_mono_subobject G M hUV.le φ) fun him_eq ↦ ?_⟩
  exact hUV_tail.ne (Subobject.eq_of_le_of_inf_kernelSubobject_eq_of_imageSubobject_eq
    hUV_tail.le (tailProj G M φ) hker_eq him_eq)

/-- **Lemma (`\label{le:free}`)**: if `x : C` has a Gröbner enrichment `G : GrobnerEnrichment C x`
and `OutMor C x` is Noetherian, then `freeRepFunctor C B x` preserves `IsNoetherianObject`. -/
theorem isNoetherianObject_freeRepFunctor_obj [HasSubobjectAB5 B] {x : C}
    (G : GrobnerEnrichment C x) [Order.IsNoetherianPoset (OutMor C x)]
    (M : B) [IsNoetherianObject M] : IsNoetherianObject ((freeRepFunctor C B x).obj M) := by
  rw [isNoetherianObject_iff_not_strictMono]; intro c hc
  choose p hp using fun n : ℕ ↦ exists_tailImage_lt_of_lt G M (hc (Nat.lt_succ_self n))
  obtain ⟨ν, hν_strict, hν_anti⟩ :=
    Order.IsNoetherianPoset.exists_strictMono_antitone (P := OutMor C x) p
  exact not_strictMono_of_wellFoundedGT _ (strictMono_nat_of_lt_succ fun i ↦ (hp (ν i)).trans_le
    ((tailImage_mono_subobject G M
      (hc.monotone (Nat.succ_le_of_lt (hν_strict (Nat.lt_succ_self i)))) (p (ν i)).2).trans
      (tailImage_antitone_outMor G M (c (ν (i + 1))) (hν_anti (Nat.lt_succ_self i)))))

end FreeNoetherian

/-! ### Order embeddings from lower sets and Birkhoff poset ideals (`le:ring`) -/

section PosetIdealEmbedding

variable {C : Type u_c} [Category.{v_c} C] {B : Type u_b} [Category.{v_b} B]
  [Abelian B] [HasCoproducts.{v_c} B]

/-- Subfunctor of `(freeRepFunctor C B x).obj M` spanned at `y : C` by the summands in
`I : LowerSet (OutMor C x)`. -/
noncomputable def lowerSetSubfunctor {x : C} (M : B) (I : LowerSet (OutMor C x)) :
    Subobject ((freeRepFunctor C B x).obj M) :=
  Subobject.ofEvalFamily (fun y ↦ subCoprod M y {φ : x ⟶ y | OutMor.mk y φ ∈ I})
    (fun {y z} ω ↦ by
      let S₁ := {φ : x ⟶ y | OutMor.mk y φ ∈ I}; let S₂ := {ψ : x ⟶ z | OutMor.mk z ψ ∈ I}
      let m : (∐ fun (_ : S₁) ↦ M) ⟶ (∐ fun (_ : S₂) ↦ M) := Sigma.desc fun s : S₁ ↦
        Sigma.ι (fun _ : S₂ ↦ M) ⟨s.1 ≫ ω, I.lower (OutMor.comp_le s.1 ω) s.2⟩
      refine Subobject.le_pullback_of_comm (((freeRepFunctor C B x).obj M).map ω)
        ((subCoprodIso M y S₁).hom ≫ m ≫ (subCoprodIso M z S₂).inv) ?_
      rw [Category.assoc, Category.assoc, subCoprodIso_inv_comp, ← Category.assoc,
        ← cancel_epi (subCoprodIso M y S₁).inv, Category.assoc, Iso.inv_hom_id_assoc,
        ← Category.assoc, show (subCoprod M y {φ | OutMor.mk y φ ∈ I}).arrow =
          (subCoprod M y S₁).arrow from rfl, subCoprodIso_inv_comp]
      exact Sigma.hom_ext _ _ fun s ↦ by
        dsimp only [m]
        rw [Sigma.ι_comp_desc_assoc, ι_comp_coprodInclSubobj, ← Category.assoc,
          ι_comp_coprodInclSubobj, freeRepIncl_naturality])

@[simp, grind =]
theorem eval_lowerSetSubfunctor {x : C} (M : B) (I : LowerSet (OutMor C x)) (y : C) :
    Subobject.eval ((freeRepFunctor C B x).obj M) y (lowerSetSubfunctor M I) =
      subCoprod M y {φ : x ⟶ y | OutMor.mk y φ ∈ I} := Subobject.eval_ofEvalFamily _ _ y

/-- **Lemma (`\label{le:ring}`)** (general form on `LowerSet`). -/
noncomputable def lowerSetOrderEmbedding {x : C} (M : B) (hM : 𝟙 M ≠ 0) :
    LowerSet (OutMor C x) ↪o Subobject ((freeRepFunctor C B x).obj M) where
  toFun := lowerSetSubfunctor M
  inj' I J h := by
    ext p; have hy := congrArg (fun S ↦
      (Subobject.eval ((freeRepFunctor C B x).obj M) p.1 S).Factors (freeRepIncl M p.2)) h
    rw [eval_lowerSetSubfunctor, eval_lowerSetSubfunctor, freeRepIncl_factors_subCoprod_iff M hM,
      freeRepIncl_factors_subCoprod_iff M hM] at hy; exact eq_iff_iff.mp hy
  map_rel_iff' {I J} := by
    refine ⟨fun h p hp ↦ ?_, fun h ↦ (Subobject.le_iff_eval_le _).mpr fun y ↦ ?_⟩
    · have hm : Subobject.eval ((freeRepFunctor C B x).obj M) p.1 (lowerSetSubfunctor M I) ≤
          Subobject.eval ((freeRepFunctor C B x).obj M) p.1 (lowerSetSubfunctor M J) :=
        (Subobject.eval ((freeRepFunctor C B x).obj M) p.1).monotone h
      rw [eval_lowerSetSubfunctor, eval_lowerSetSubfunctor] at hm
      exact (freeRepIncl_factors_subCoprod_iff M hM _ p.2).mp
        (Subobject.factors_of_le _ hm ((freeRepIncl_factors_subCoprod_iff M hM _ p.2).mpr hp))
    · change Subobject.eval ((freeRepFunctor C B x).obj M) y (lowerSetSubfunctor M I) ≤
        Subobject.eval ((freeRepFunctor C B x).obj M) y (lowerSetSubfunctor M J)
      rw [eval_lowerSetSubfunctor, eval_lowerSetSubfunctor]
      exact subCoprod_mono M y fun _ hφ ↦ h hφ

/-- **Lemma (`\label{le:ring}`)** (general form on `Order.PosetIdeal`). -/
noncomputable def posetIdealOrderEmbedding {x : C} (M : B) (hM : 𝟙 M ≠ 0) :
    Order.PosetIdeal (OutMor C x) ↪o Subobject ((freeRepFunctor C B x).obj M) :=
  Order.PosetIdeal.toLowerSetOrderEmbedding.trans (lowerSetOrderEmbedding M hM)

end PosetIdealEmbedding

end CategoryTheory.Abelian

namespace ModuleCat

open CategoryTheory CategoryTheory.Abelian

/-- **Lemma (`\label{le:ring}`)** for `LowerSet` on `ModuleCat A`. -/
noncomputable def freeRepLowerSetOrderEmbedding {C : Type u_c} [Category.{v_c} C]
    (A : Type u) [Ring A] [Nontrivial A] [HasCoproducts.{v_c} (ModuleCat.{u} A)] (x : C) :
    LowerSet (OutMor C x) ↪o
      Subobject ((freeRepFunctor C (ModuleCat.{u} A) x).obj (ModuleCat.of A A)) :=
  lowerSetOrderEmbedding (ModuleCat.of A A) fun h ↦
    one_ne_zero (congrArg (fun φ : ModuleCat.of A A ⟶ _ ↦ φ.hom (1 : A)) h)

/-- **Lemma (`\label{le:ring}`)** for `Order.PosetIdeal` on `ModuleCat A`. -/
noncomputable def freeRepPosetIdealOrderEmbedding {C : Type u_c} [Category.{v_c} C]
    (A : Type u) [Ring A] [Nontrivial A] [HasCoproducts.{v_c} (ModuleCat.{u} A)] (x : C) :
    Order.PosetIdeal (OutMor C x) ↪o
      Subobject ((freeRepFunctor C (ModuleCat.{u} A) x).obj (ModuleCat.of A A)) :=
  posetIdealOrderEmbedding (ModuleCat.of A A) fun h ↦
    one_ne_zero (congrArg (fun φ : ModuleCat.of A A ⟶ _ ↦ φ.hom (1 : A)) h)

end ModuleCat

namespace CategoryTheory.Abelian

/-! ### Krause's locally Noetherian and locally finite functor-category theorems -/

section MainTheorems

/-- **Grothendieck locally Noetherian functor theorem**: for small `C : Type u_c` with
`∀ x, Nonempty (GrobnerEnrichment C x)`, `∀ x, IsNoetherianPoset (OutMor C x)`, `[UnivLE.{u_c, w}]`,
and `w`-Grothendieck locally Noetherian `B`, `C ⥤ B` is `w`-Grothendieck locally Noetherian. -/
theorem isLocallyNoetherianCat_functor_of_isNoetherianPoset
    {C : Type u_c} [SmallCategory C] (hG : ∀ x : C, Nonempty (GrobnerEnrichment C x))
    (hNoeth : ∀ x : C, Order.IsNoetherianPoset (OutMor C x))
    (B : Type u_b) [Category.{v_b} B] [Abelian B] [IsGrothendieckAbelian.{w} B]
    [IsLocallyNoetherianCat.{w} B] [UnivLE.{u_c, w}] :
    let _ : IsGrothendieckAbelian.{w} (C ⥤ B) := isGrothendieckAbelian_functor_of_univLE
    IsLocallyNoetherianCat.{w} (C ⥤ B) := by
  have := IsGrothendieckAbelian.hasColimits B; have := hasColimitsOfSizeOfUnivLE.{w, w, u_c, u_c} B
  have : IsGrothendieckAbelian.{w} (C ⥤ B) := isGrothendieckAbelian_functor_of_univLE
  refine IsLocallyNoetherianCat.of_isSeparating (P := _) ?_ (isSeparating_freeRepFunctor C B
    (IsLocallyNoetherianCat.isSeparating_isNoetherianObject.{w} (A := B)))
  rintro _ ⟨x, N, hN, rfl⟩
  have : IsNoetherianObject N := (isNoetherianObject.is_iff N).mpr hN; have := hNoeth x
  exact (isNoetherianObject.is_iff _).mp
    (isNoetherianObject_freeRepFunctor_obj (Classical.choice (hG x)) N)

private lemma essentiallySmall_noetherianObject (A_cat : Type u) [Category.{v} A_cat] :
    LocallySmall.{max w u v} A_cat ∧
      EssentiallySmall.{max w u v} (isNoetherianObject (C := A_cat)).FullSubcategory :=
  let _ : LocallySmall.{max w u v} A_cat := ⟨fun _ _ ↦ ⟨ULift.{max w u} _, ⟨Equiv.ulift.symm⟩⟩⟩
  let _ : Small.{max w u v} (isNoetherianObject (C := A_cat)).FullSubcategory :=
    ⟨ULift.{max w v} _, ⟨Equiv.ulift.symm⟩⟩
  ⟨inferInstance, essentiallySmall_of_small_of_locallySmall _⟩

/-- **Universal locally Noetherian functor theorem**: if `C : Type w` is small with
`∀ x, Nonempty (GrobnerEnrichment C x)` and `∀ x, IsNoetherianPoset (OutMor C x)`, then
`C ⥤ A_cat` is locally Noetherian abelian for every locally Noetherian abelian category `A_cat`
with subobject LUBs and `(AB5)`. -/
theorem isLocallyNoetherianAbelian_functor_of_isNoetherianPoset
    {C : Type w} [SmallCategory C] (hG : ∀ x : C, Nonempty (GrobnerEnrichment C x))
    (hNoeth : ∀ x : C, Order.IsNoetherianPoset (OutMor C x))
    (A_cat : Type u) [Category.{v} A_cat] [Abelian A_cat]
    [∀ Z : A_cat, HasSubobjectLUB Z] [HasSubobjectAB5 A_cat] [IsLocallyNoetherianAbelian A_cat] :
    IsLocallyNoetherianAbelian (C ⥤ A_cat) := by
  obtain ⟨_, _⟩ := essentiallySmall_noetherianObject.{w} A_cat
  let B := GabrielCompletion.{max w u v} A_cat
  have : IsGrothendieckAbelian.{max w u v} (C ⥤ B) :=
    @isGrothendieckAbelian_functor_of_univLE C _ B _ _ _ _
  have := isLocallyNoetherianCat_functor_of_isNoetherianPoset hG hNoeth B
  exact Functor.isLocallyNoetherianAbelian_of_essImage
    ((Functor.whiskeringRight C A_cat B).obj (gabrielLexFunctor.{max w u v} A_cat))

/-- Converse: if `A` is nontrivial and `C ⥤ ModuleCat.{u} A` is locally Noetherian abelian, then
`OutMor C x` is Noetherian for every `x : C`. -/
theorem isNoetherianPoset_outMor_of_isLocallyNoetherianAbelian
    {C : Type w} [SmallCategory C] (A : Type u) [Ring A] [Nontrivial A] [UnivLE.{w, u}]
    (hLoc : IsLocallyNoetherianAbelian (C ⥤ ModuleCat.{u} A)) :
    ∀ x : C, Order.IsNoetherianPoset (OutMor C x) := fun x ↦ by
  have := hasColimitsOfSizeOfUnivLE.{u, u, w, w} (ModuleCat.{u} A)
  have : IsNoetherianObject ((freeRepFunctor C (ModuleCat.{u} A) x).obj (ModuleCat.of A A)) :=
    (IsLocallyNoetherianAbelian.isNoetherianObject_iff_isFGObject _).mpr
      (isFGObject_freeRepFunctor_obj x (ModuleCat.of A A))
  exact ⟨(ModuleCat.freeRepPosetIdealOrderEmbedding A x).wellFoundedGT⟩

/-- **Main Theorem (`\label{th:repnoeth-general}`)**: for small `C : Type w` with a Gröbner
enrichment at every object and left Noetherian nontrivial `A : Type u` (`[UnivLE.{w, u}]`), TFAE:
`∀ x, IsNoetherianPoset (OutMor C x)`, universal `IsLocallyNoetherianAbelian (C ⥤ A_cat)`, and
`IsLocallyNoetherianAbelian (C ⥤ ModuleCat.{u} A)`. -/
theorem isLocallyNoetherianAbelian_functor_tfae
    (C : Type w) [SmallCategory C] (hG : ∀ x : C, Nonempty (GrobnerEnrichment C x))
    (A : Type u) [Ring A] [IsNoetherianRing A] [Nontrivial A] [UnivLE.{w, u}] :
    List.TFAE
      [∀ x : C, Order.IsNoetherianPoset (OutMor C x),
       ∀ (A_cat : Type (u + 1)) [Category.{u} A_cat] [Abelian A_cat]
         [∀ Z : A_cat, HasSubobjectLUB Z] [HasSubobjectAB5 A_cat]
         [IsLocallyNoetherianAbelian A_cat], IsLocallyNoetherianAbelian (C ⥤ A_cat),
       IsLocallyNoetherianAbelian (C ⥤ ModuleCat.{u} A)] := by
  tfae_have 1 → 2 := fun hN A_c _ _ _ _ _ ↦
    isLocallyNoetherianAbelian_functor_of_isNoetherianPoset hG hN A_c
  tfae_have 2 → 3 := fun hAll ↦ hAll (ModuleCat.{u} A)
  tfae_have 3 → 1 := fun hMod ↦ isNoetherianPoset_outMor_of_isLocallyNoetherianAbelian A hMod
  tfae_finish

/-- Grothendieck `IsLocallyNoetherianCat` form of `\label{th:repnoeth-general}`. -/
theorem isLocallyNoetherianCat_functor_tfae
    (C : Type w) [SmallCategory C] (hG : ∀ x : C, Nonempty (GrobnerEnrichment C x))
    (A : Type w) [Ring A] [IsNoetherianRing A] [Nontrivial A] :
    List.TFAE
      [∀ x : C, Order.IsNoetherianPoset (OutMor C x),
       ∀ (B : Type (w + 1)) [Category.{w} B] [Abelian B] [IsGrothendieckAbelian.{w} B]
         [IsLocallyNoetherianCat.{w} B], IsLocallyNoetherianCat.{w} (C ⥤ B),
       IsLocallyNoetherianCat.{w} (C ⥤ ModuleCat.{w} A)] := by
  tfae_have 1 → 2 := fun hN B _ _ _ _ ↦ isLocallyNoetherianCat_functor_of_isNoetherianPoset hG hN B
  tfae_have 2 → 3 := fun hAll ↦ hAll (ModuleCat.{w} A)
  tfae_have 3 → 1 := fun _ ↦ isNoetherianPoset_outMor_of_isLocallyNoetherianAbelian A inferInstance
  tfae_finish

/-- **Grothendieck locally finite functor theorem**: if `C : Type u_c` is small with
`∀ x : C, Finite (OutMor C x)`, `[UnivLE.{u_c, w}]`, and `B` is `w`-Grothendieck locally finite,
then `C ⥤ B` is `w`-Grothendieck locally finite. -/
theorem isLocallyFiniteCat_functor_of_finite_outMor
    {C : Type u_c} [SmallCategory C] (hFin : ∀ x : C, Finite (OutMor C x))
    (B : Type u_b) [Category.{v_b} B] [Abelian B] [IsGrothendieckAbelian.{w} B]
    [IsLocallyFiniteCat.{w} B] [UnivLE.{u_c, w}] :
    let _ : IsGrothendieckAbelian.{w} (C ⥤ B) := isGrothendieckAbelian_functor_of_univLE
    IsLocallyFiniteCat.{w} (C ⥤ B) := by
  have := IsGrothendieckAbelian.hasColimits B; have := hasColimitsOfSizeOfUnivLE.{w, w, u_c, u_c} B
  have : IsGrothendieckAbelian.{w} (C ⥤ B) := isGrothendieckAbelian_functor_of_univLE
  refine IsLocallyFiniteCat.of_isSeparating (P := _) ?_ (isSeparating_freeRepFunctor C B
    (IsLocallyFiniteCat.isSeparating_isFiniteLengthObject.{w} (A := B)))
  rintro _ ⟨x, M, hM, rfl⟩
  have : IsFiniteLengthObject M := hM; have := hFin x
  exact isFiniteLengthObject_freeRepFunctor_obj_of_finite_outMor x M

/-- **Universal locally finite functor theorem**: if `C : Type w` is small with
`∀ x : C, Finite (OutMor C x)`, then `C ⥤ A_cat` is locally finite for every locally finite abelian
category `A_cat` with subobject LUBs and `(AB5)`. -/
theorem isLocallyFiniteAbelian_functor_of_finite_outMor
    {C : Type w} [SmallCategory C] (hFin : ∀ x : C, Finite (OutMor C x))
    (A_cat : Type u) [Category.{v} A_cat] [Abelian A_cat]
    [∀ Z : A_cat, HasSubobjectLUB Z] [HasSubobjectAB5 A_cat] [IsLocallyFiniteAbelian A_cat] :
    IsLocallyFiniteAbelian (C ⥤ A_cat) := by
  obtain ⟨_, _⟩ := essentiallySmall_noetherianObject.{w} A_cat
  let B := GabrielCompletion.{max w u v} A_cat
  have : IsGrothendieckAbelian.{max w u v} (C ⥤ B) :=
    @isGrothendieckAbelian_functor_of_univLE C _ B _ _ _ _
  have := isLocallyFiniteCat_functor_of_finite_outMor hFin B
  exact Functor.isLocallyFiniteAbelian_of_essImage
    ((Functor.whiskeringRight C A_cat B).obj (gabrielLexFunctor.{max w u v} A_cat))

/-- Unconditional converse: `IsLocallyFiniteAbelian (C ⥤ ModuleCat.{u} A)` forces the poset
antisymmetrization of `OutMor C x` to be finite. -/
theorem finite_antisymmetrization_outMor_of_isLocallyFiniteAbelian
    {C : Type w} [SmallCategory C] (A : Type u) [Ring A] [Nontrivial A] [UnivLE.{w, u}]
    (hLoc : IsLocallyFiniteAbelian (C ⥤ ModuleCat.{u} A)) :
    ∀ x : C, Finite (Antisymmetrization (OutMor C x) (· ≤ ·)) := fun x ↦ by
  have := hasColimitsOfSizeOfUnivLE.{u, u, w, w} (ModuleCat.{u} A)
  have : IsFiniteLengthObject ((freeRepFunctor C (ModuleCat.{u} A) x).obj (ModuleCat.of A A)) :=
    (IsLocallyFiniteAbelian.isFiniteLengthObject_iff_isFGObject _).mpr
      (isFGObject_freeRepFunctor_obj x (ModuleCat.of A A))
  let ePos := ModuleCat.freeRepPosetIdealOrderEmbedding A x
  let Q := Antisymmetrization (OutMor C x) (· ≤ ·)
  let eLower : LowerSet Q ↪o LowerSet (OutMor C x) :=
    { toFun L := ⟨toAntisymmetrization (· ≤ ·) ⁻¹' (L : Set Q), fun _ _ hab hb ↦
        L.lower (toAntisymmetrization_mono hab) hb⟩
      inj' L₁ L₂ h := by ext q; induction q using Antisymmetrization.ind with
        | _ a => exact Set.ext_iff.mp (congrArg SetLike.coe h) a
      map_rel_iff' := ⟨fun h q hq ↦ by induction q using Antisymmetrization.ind with
        | _ a => exact h hq, fun h _ ha ↦ h ha⟩ }
  have := Order.PosetIdeal.wellFoundedGT_iff_wellFoundedGT_lowerSet.mp ePos.wellFoundedGT
  have := Order.PosetIdeal.wellFoundedLT_iff_wellFoundedLT_lowerSet.mp ePos.wellFoundedLT
  exact LowerSet.wellFoundedGT_and_wellFoundedLT_iff_finite.mp
    ⟨eLower.wellFoundedGT, eLower.wellFoundedLT⟩

private lemma finite_outMor_of_isLocallyFiniteAbelian_of_isAntisymm
    {C : Type w} [SmallCategory C]
    [∀ x : C, Std.Antisymm (· ≤ · : OutMor C x → OutMor C x → Prop)]
    (A : Type u) [Ring A] [Nontrivial A] [UnivLE.{w, u}]
    (hLoc : IsLocallyFiniteAbelian (C ⥤ ModuleCat.{u} A)) :
    ∀ x : C, Finite (OutMor C x) := fun x ↦ by
  have := finite_antisymmetrization_outMor_of_isLocallyFiniteAbelian A hLoc x
  refine Finite.of_injective (toAntisymmetrization (α := OutMor C x) (· ≤ ·)) fun p q h ↦ ?_
  rw [toAntisymmetrization_eq] at h; exact antisymm h.1 h.2

/-- **Locally finite functor-category theorem (`\label{th:locfinite}`)** for antisymmetric small
categories `C : Type w` and left Artinian nontrivial rings `A : Type u` with `[UnivLE.{w, u}]`. -/
theorem isLocallyFiniteAbelian_functor_tfae
    (C : Type w) [SmallCategory C]
    [∀ x : C, Std.Antisymm (· ≤ · : OutMor C x → OutMor C x → Prop)]
    (A : Type u) [Ring A] [IsArtinianRing A] [Nontrivial A] [UnivLE.{w, u}] :
    List.TFAE
      [∀ x : C, Finite (OutMor C x),
       ∀ (A_cat : Type (u + 1)) [Category.{u} A_cat] [Abelian A_cat]
         [∀ Z : A_cat, HasSubobjectLUB Z] [HasSubobjectAB5 A_cat] [IsLocallyFiniteAbelian A_cat],
         IsLocallyFiniteAbelian (C ⥤ A_cat),
       IsLocallyFiniteAbelian (C ⥤ ModuleCat.{u} A)] := by
  tfae_have 1 → 2 := fun hF A_c _ _ _ _ _ ↦ isLocallyFiniteAbelian_functor_of_finite_outMor hF A_c
  tfae_have 2 → 3 := fun hAll ↦ hAll (ModuleCat.{u} A)
  tfae_have 3 → 1 := fun hMod ↦ finite_outMor_of_isLocallyFiniteAbelian_of_isAntisymm A hMod
  tfae_finish

/-- Grothendieck `IsLocallyFiniteCat` form of `\label{th:locfinite}`. -/
theorem isLocallyFiniteCat_functor_tfae
    (C : Type w) [SmallCategory C]
    [∀ x : C, Std.Antisymm (· ≤ · : OutMor C x → OutMor C x → Prop)]
    (A : Type w) [Ring A] [IsArtinianRing A] [Nontrivial A] :
    List.TFAE
      [∀ x : C, Finite (OutMor C x),
       ∀ (B : Type (w + 1)) [Category.{w} B] [Abelian B] [IsGrothendieckAbelian.{w} B]
         [IsLocallyFiniteCat.{w} B], IsLocallyFiniteCat.{w} (C ⥤ B),
       IsLocallyFiniteCat.{w} (C ⥤ ModuleCat.{w} A)] := by
  tfae_have 1 → 2 := fun hF B _ _ _ _ ↦ isLocallyFiniteCat_functor_of_finite_outMor hF B
  tfae_have 2 → 3 := fun hAll ↦ hAll (ModuleCat.{w} A)
  tfae_have 3 → 1 := fun _ ↦
    finite_outMor_of_isLocallyFiniteAbelian_of_isAntisymm A inferInstance
  tfae_finish

end MainTheorems

/-! ### `[Nontrivial]` Witnesses and Sharpness Counterexamples -/

section Witnesses

private noncomputable def grobnerEnrichmentOfSubsingleton {C : Type u_c} [Category.{v_c} C] (x : C)
    [∀ y : C, Subsingleton (x ⟶ y)] : GrobnerEnrichment C x where
  homOrder _ := by
    classical
    exact
      { le := fun _ _ ↦ True, lt := fun _ _ ↦ False, le_refl _ := trivial,
        le_trans _ _ _ _ _ := trivial, le_antisymm a b _ _ := Subsingleton.elim a b,
        le_total _ _ := Or.inl trivial, lt_iff_le_not_ge _ _ := by simp,
        toDecidableLE := fun _ _ ↦ isTrue trivial }
  strictMono_comp_right' _ h := False.elim h
  wellFoundedGT' _ := ⟨fun a ↦ Acc.intro a fun _ h ↦ False.elim h⟩

/-- Sharpness of `[Nontrivial A]` in `ModuleCat.posetIdealOrderEmbedding_freeRep`: over `ZMod 1`
no order embedding `Order.PosetIdeal (OutMor (Fin 2) 0) ↪o Subobject (freeRep ...)` exists. -/
theorem not_exists_orderEmbedding_posetIdeal_zmod_one :
    ¬ Nonempty (Order.PosetIdeal (OutMor (Fin 2) (0 : Fin 2)) ↪o
      Subobject ((freeRepFunctor (Fin 2) (ModuleCat.{0} (ZMod 1)) 0).obj
        (ModuleCat.of (ZMod 1) (ZMod 1)))) := by
  rintro ⟨e⟩
  let p₀ : OutMor (Fin 2) (0 : Fin 2) := OutMor.mk 0 (homOfLE (by decide))
  let p₁ : OutMor (Fin 2) (0 : Fin 2) := OutMor.mk 1 (homOfLE (by decide))
  have hne : Order.PosetIdeal.principal p₀ ≠ Order.PosetIdeal.principal p₁ := fun heq ↦ by
    obtain ⟨χ, _⟩ := OutMor.le_iff.mp (Order.PosetIdeal.mem_principal_iff.mp
      (heq ▸ Order.PosetIdeal.mem_principal_self p₀))
    exact absurd (leOfHom χ) (by decide)
  have hzM : IsZero (ModuleCat.of (ZMod 1) (ZMod 1)) := (IsZero.iff_id_eq_zero _).mpr
    (ModuleCat.hom_ext (LinearMap.ext fun _ ↦ Subsingleton.elim _ _))
  have hzF : IsZero ((freeRepFunctor (Fin 2) (ModuleCat.{0} (ZMod 1)) 0).obj
      (ModuleCat.of (ZMod 1) (ZMod 1))) := (IsZero.iff_id_eq_zero _).mpr
    (NatTrans.ext (funext fun _ ↦ Sigma.hom_ext _ _ fun _ ↦ hzM.eq_of_src _ _))
  exact hne (e.injective (@Subsingleton.elim _ (Subobject.subsingleton_of_isZero hzF) _ _))

/-- Finite positive witness: `(Fin 2) ⥤ ModuleCat.{0} (ZMod 2)` is locally finite Grothendieck. -/
theorem isLocallyFiniteCat_fin_two_zmod_two :
    let _ : IsGrothendieckAbelian.{0} (Fin 2 ⥤ ModuleCat.{0} (ZMod 2)) :=
      isGrothendieckAbelian_functor_of_univLE
    IsLocallyFiniteCat.{0} (Fin 2 ⥤ ModuleCat.{0} (ZMod 2)) :=
  isLocallyFiniteCat_functor_of_finite_outMor
    (fun x ↦ inferInstanceAs (Finite (Σ y : Fin 2, x ⟶ y))) (ModuleCat.{0} (ZMod 2))

private theorem isNoetherianPoset_outMor_nat (x : ℕ) : Order.IsNoetherianPoset (OutMor ℕ x) :=
  OrderEmbedding.isNoetherianPoset (P := OutMor ℕ x) (Q := ℕᵒᵈ)
    { toFun p := OrderDual.toDual p.1
      inj' _ _ h := OutMor.ext (OrderDual.toDual.injective h) (Subsingleton.elim _ _)
      map_rel_iff' := ⟨fun h ↦ OutMor.le_iff.mpr ⟨homOfLE h, Subsingleton.elim _ _⟩,
        fun h ↦ let ⟨χ, _⟩ := OutMor.le_iff.mp h; leOfHom χ⟩ }

/-- Infinite positive witness: `ℕ ⥤ ModuleCat.{0} (ZMod 2)` is locally Noetherian. -/
theorem isLocallyNoetherianCat_nat_zmod_two :
    let _ : IsGrothendieckAbelian.{0} (ℕ ⥤ ModuleCat.{0} (ZMod 2)) :=
      isGrothendieckAbelian_functor_of_univLE
    IsLocallyNoetherianCat.{0} (ℕ ⥤ ModuleCat.{0} (ZMod 2)) :=
  isLocallyNoetherianCat_functor_of_isNoetherianPoset (fun x ↦ ⟨grobnerEnrichmentOfSubsingleton x⟩)
    isNoetherianPoset_outMor_nat (ModuleCat.{0} (ZMod 2))

/-- Separation witness: `ℕ ⥤ ModuleCat.{0} (ZMod 2)` is locally Noetherian, not locally finite. -/
theorem not_isLocallyFiniteAbelian_nat_zmod_two :
    ¬ IsLocallyFiniteAbelian (ℕ ⥤ ModuleCat.{0} (ZMod 2)) := fun hfin ↦ by
  have : ∀ x : ℕ, Std.Antisymm (· ≤ · : OutMor ℕ x → OutMor ℕ x → Prop) := fun x ↦
    ⟨fun _ _ hpq hqp ↦ let ⟨χ₁, _⟩ := OutMor.le_iff.mp hpq; let ⟨χ₂, _⟩ := OutMor.le_iff.mp hqp
      OutMor.ext (Nat.le_antisymm (leOfHom χ₂) (leOfHom χ₁)) (Subsingleton.elim _ _)⟩
  exact (Infinite.of_injective (fun n : ℕ ↦ OutMor.mk n (homOfLE n.zero_le)) fun _ _ h ↦ by
    cases h; rfl).not_finite (finite_outMor_of_isLocallyFiniteAbelian_of_isAntisymm (ZMod 2) hfin 0)

/-- Two-object category with `Hom src dst = ℕ` and trivial endomorphisms: admits a Gröbner
enrichment at every object, yet fails `Order.IsNoetherianPoset (OutMor _ src)`. -/
inductive ParallelNatArrow : Type | src | dst deriving DecidableEq

namespace ParallelNatArrow

/-- Hom-types of `ParallelNatArrow`. -/
def Hom : ParallelNatArrow → ParallelNatArrow → Type
  | src, src => PUnit | dst, dst => PUnit | src, dst => ℕ | dst, src => Empty

instance instSmallCategory : SmallCategory ParallelNatArrow where
  Hom := Hom; id | src => PUnit.unit | dst => PUnit.unit
  comp {X Y Z} f g := match X, Y, Z, f, g with
    | src, src, src, _, _ => PUnit.unit | src, src, dst, _, n => n
    | src, dst, dst, n, _ => n | dst, dst, dst, _, _ => PUnit.unit
    | dst, src, _, e, _ => Empty.elim e | _, dst, src, _, e => Empty.elim e
  id_comp {X Y} f := by cases X <;> cases Y <;> first | rfl | exact Empty.elim f
  comp_id {X Y} f := by cases X <;> cases Y <;> first | rfl | exact Empty.elim f
  assoc {W X Y Z} f g h := by cases W <;> cases X <;> cases Y <;> cases Z <;>
    first | rfl | exact Empty.elim f | exact Empty.elim g | exact Empty.elim h

private def grobnerEnrichmentSrc : GrobnerEnrichment ParallelNatArrow src where
  homOrder y := match y with
    | src => (inferInstance : LinearOrder PUnit) | dst => (inferInstance : LinearOrder ℕᵒᵈ)
  strictMono_comp_right' {y z φ ψ} ω h := by
    cases y <;> cases z <;> first
      | exact False.elim (@lt_irrefl PUnit (inferInstance : LinearOrder PUnit).toPreorder φ h)
      | exact Empty.elim ω | simpa [CategoryStruct.comp] using h
  wellFoundedGT'
    | src => (inferInstance : WellFoundedGT PUnit) | dst => (inferInstance : WellFoundedGT ℕᵒᵈ)

theorem has_grobner : ∀ x : ParallelNatArrow, Nonempty (GrobnerEnrichment ParallelNatArrow x)
  | src => ⟨grobnerEnrichmentSrc⟩
  | dst => let _ : ∀ y : ParallelNatArrow, Subsingleton (dst ⟶ y) := fun
      | src => (inferInstance : Subsingleton Empty) | dst => (inferInstance : Subsingleton PUnit)
    ⟨grobnerEnrichmentOfSubsingleton dst⟩

theorem not_isLocallyNoetherianAbelian :
    ¬ IsLocallyNoetherianAbelian (ParallelNatArrow ⥤ ModuleCat.{0} (ZMod 2)) := fun hloc ↦ by
  have := isNoetherianPoset_outMor_of_isLocallyNoetherianAbelian (ZMod 2) hloc src
  obtain ⟨ν, hν_strict, hν_anti⟩ := Order.IsNoetherianPoset.exists_strictMono_antitone
    (P := OutMor ParallelNatArrow src) (fun n : ℕ ↦ OutMor.mk dst n)
  obtain ⟨χ, hχ⟩ := OutMor.le_iff.mp (hν_anti Nat.zero_lt_one)
  change ν 0 = ν 1 at hχ; exact (hν_strict Nat.zero_lt_one).ne hχ

end ParallelNatArrow

/-- Indiscrete groupoid on `ℕ`: equivalent to `Discrete PUnit`, hence locally finite for all
locally finite `A_cat`, yet `OutMor ChaoticNat ⟨0⟩` is infinite (witnessing `Std.Antisymm`
sharpness in `isLocallyFiniteAbelian_functor_tfae`). -/
structure ChaoticNat : Type where
  /-- Underlying natural-number index. -/
  val : ℕ deriving DecidableEq

namespace ChaoticNat

instance instSmallCategory : SmallCategory ChaoticNat where
  Hom _ _ := PUnit; id _ := PUnit.unit; comp _ _ := PUnit.unit

instance instSubsingletonHom (x y : ChaoticNat) : Subsingleton (x ⟶ y) :=
  (inferInstance : Subsingleton PUnit)

theorem has_grobner (x : ChaoticNat) : Nonempty (GrobnerEnrichment ChaoticNat x) :=
  ⟨grobnerEnrichmentOfSubsingleton x⟩

theorem infinite_outMor : ¬ Finite (OutMor ChaoticNat ⟨0⟩) :=
  (Infinite.of_injective (fun n : ℕ ↦ OutMor.mk ⟨n⟩ PUnit.unit)
    fun _ _ h ↦ by cases h; rfl).not_finite

/-- Equivalence `(ChaoticNat ⥤ A_cat) ≌ A_cat` given by evaluation at `⟨0⟩`. -/
def functorEquiv (A_cat : Type u) [Category.{v} A_cat] : (ChaoticNat ⥤ A_cat) ≌ A_cat where
  functor := (evaluation ChaoticNat A_cat).obj ⟨0⟩; inverse := Functor.const ChaoticNat
  unitIso := NatIso.ofComponents
    (fun F ↦ NatIso.ofComponents (fun _ ↦ F.mapIso ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩) fun {_ _} _ ↦
      by dsimp; rw [← F.map_comp, Category.comp_id]; exact congrArg F.map (Subsingleton.elim _ _))
    fun {_ _} α ↦ by ext x; dsimp; exact (α.naturality (PUnit.unit : ⟨0⟩ ⟶ x)).symm
  counitIso := Iso.refl _
  functor_unitIso_comp F := by
    dsimp; rw [Category.comp_id]; exact (congrArg F.map (Subsingleton.elim _ _)).trans (F.map_id _)

theorem isLocallyFiniteAbelian (A_cat : Type u) [Category.{v} A_cat] [Abelian A_cat]
    [IsLocallyFiniteAbelian A_cat] : IsLocallyFiniteAbelian (ChaoticNat ⥤ A_cat) :=
  let e := functorEquiv A_cat
  let _ : e.functor.essImage.IsClosedUnderSubobjects :=
    { prop_of_mono {Z _} _ _ _ := ⟨e.inverse.obj Z, ⟨e.counitIso.app Z⟩⟩ }
  Functor.isLocallyFiniteAbelian_of_essImage e.functor

end ChaoticNat

end Witnesses

end CategoryTheory.Abelian
