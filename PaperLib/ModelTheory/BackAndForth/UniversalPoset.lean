module

public import PaperLib.ModelTheory.BackAndForth.Fraisse
public import Mathlib.Order.Minimal
public import Mathlib.Order.Sum.Order
public import TauCeti.ModelTheory.Order

/-!
# The Countable Universal Homogeneous Poset

Strong amalgamation for partially ordered sets, the Fraïssé class of finite partial orders in
`FirstOrder.Language.order`, and the order-theoretic and model-theoretic theory of the countable
universal homogeneous poset (the countable random poset):

1. **Strong Amalgamation of Arbitrary Posets**: explicit amalgamation carrier `Order.PosetAmalgam`
   gluing `B` and `C` along order embeddings `f : A ↪o B` and `g : A ↪o C` across arbitrary
   universes, preserving finiteness and countability and satisfying
   `inl b = inr c ↔ ∃ a, f a = b ∧ g a = c`.
2. **Order-Language Bridge and the Fraïssé Class of Finite Posets**: bundled equivalences
   identifying `M ↪[Language.order] N` with `M ↪o N` and `M ≃[Language.order] N` with `M ≃o N`,
   and `FirstOrder.Language.isFraisse_finite_partialOrder` in every universe.
3. **Homogeneous Posets, Strict Order Cuts, and Universal Homogeneous Posets**: definitions of
   `Order.IsHomogeneousPoset`, `Order.IsStrictOrderCut`, `Order.HasFiniteCutExtension`, and
   `Order.IsUniversalHomogeneousPoset`, equivalence with `FirstOrder.Language.IsUltrahomogeneous`,
   and universe-polymorphic finite universality and finite partial-automorphism extension.
4. **Existence, Cut-Extension Characterization, Countable Universality, and Uniqueness**:
   canonical carrier `Order.UniversalHomogeneousPoset : Type` with internal Scott rank `1`,
   equivalences with `FirstOrder.Language.IsFraisseLimit` and countable
   `Order.HasFiniteCutExtension`, countable universality, isomorphism uniqueness across universes,
   self-duality, density, incomparability, and absence of minimal and maximal elements.
5. **Independence of Universality and Homogeneity**: separation witnesses on `ℚ` and
   `Order.UniversalHomogeneousPoset ⊕ ℚ`.

## Main declarations

- `Order.PosetAmalgam`, `Order.PosetAmalgam.inl`, `Order.PosetAmalgam.inr`,
  `Order.exists_strong_amalgamation_poset`
- `FirstOrder.Language.order.embeddingEquivOrderEmbedding`,
  `FirstOrder.Language.order.equivEquivOrderIso`,
  `FirstOrder.Language.isFraisse_finite_partialOrder`
- `Order.IsHomogeneousPoset`, `Order.isHomogeneousPoset_iff_isUltrahomogeneous`,
  `Order.IsStrictOrderCut`, `Order.HasFiniteCutExtension`, `Order.IsUniversalHomogeneousPoset`
- `Order.UniversalHomogeneousPoset`,
  `Order.isUniversalHomogeneousPoset_universalHomogeneousPoset`,
  `Order.internalScottRank_universalHomogeneousPoset`
- `Order.isUniversalHomogeneousPoset_iff_hasFiniteCutExtension`,
  `Order.isUniversalHomogeneousPoset_iff_isFraisseLimit`,
  `Order.IsUniversalHomogeneousPoset.exists_orderEmbedding_extending`,
  `Order.IsUniversalHomogeneousPoset.nonempty_orderEmbedding_of_countable`,
  `Order.IsUniversalHomogeneousPoset.nonempty_orderIso`,
  `Order.IsUniversalHomogeneousPoset.exists_lt`,
  `Order.IsUniversalHomogeneousPoset.exists_gt`
- `Order.isHomogeneousPoset_rat`, `Order.not_isUniversalHomogeneousPoset_rat`,
  `Order.not_isHomogeneousPoset_universalHomogeneousPoset_sum_rat`
-/

@[expose] public section

universe u v w u₁ u₂ u₃
open scoped FirstOrder

/-! ### 1. Strong Amalgamation of Arbitrary Posets -/

namespace Order
section PosetAmalgam

variable {A : Type u₁} {B : Type u₂} {C : Type u₃}
variable [PartialOrder A] [PartialOrder B] [PartialOrder C]

/-- Strong amalgamation pushout carrier of partially ordered sets `B` and `C` along order embeddings
`f : A ↪o B` and `g : A ↪o C`, realized on `B ⊕ {c : C // c ∉ Set.range g}`. -/
@[ext] structure PosetAmalgam (f : A ↪o B) (g : A ↪o C) : Type (max u₂ u₃) where
  /-- Underlying element of `B ⊕ {c : C // c ∉ Set.range g}`. -/
  raw : B ⊕ {c : C // c ∉ Set.range g}

namespace PosetAmalgam
section Defs
variable (f : A ↪o B) (g : A ↪o C)

/-- Interpolated partial order on `PosetAmalgam f g`. -/
instance instPartialOrder : PartialOrder (PosetAmalgam f g) where
  le x y := match x.raw, y.raw with
    | .inl b₁, .inl b₂ => b₁ ≤ b₂
    | .inl b, .inr c => ∃ a : A, b ≤ f a ∧ g a ≤ c.1
    | .inr c, .inl b => ∃ a : A, c.1 ≤ g a ∧ f a ≤ b
    | .inr c₁, .inr c₂ => c₁.1 ≤ c₂.1
  le_refl x := by rcases x with ⟨b | c⟩; exacts [le_refl b, le_refl c.1]
  le_trans x y z hxy hyz := by
    rcases x with ⟨b₁ | c₁⟩ <;> rcases y with ⟨b₂ | c₂⟩ <;> rcases z with ⟨b₃ | c₃⟩
    · exact hxy.trans hyz
    · obtain ⟨a, hb, hg⟩ := hyz; exact ⟨a, hxy.trans hb, hg⟩
    · obtain ⟨a₁, hb₁, hg₁⟩ := hxy; obtain ⟨a₂, hg₂, hb₃⟩ := hyz
      exact hb₁.trans ((f.map_rel_iff.mpr (g.map_rel_iff.mp (hg₁.trans hg₂))).trans hb₃)
    · obtain ⟨a, hb₁, hg⟩ := hxy; exact ⟨a, hb₁, hg.trans hyz⟩
    · obtain ⟨a, hc₁, hb₂⟩ := hxy; exact ⟨a, hc₁, hb₂.trans hyz⟩
    · obtain ⟨a₁, hc₁, hb₁⟩ := hxy; obtain ⟨a₂, hb₂, hc₃⟩ := hyz
      exact hc₁.trans ((g.map_rel_iff.mpr (f.map_rel_iff.mp (hb₁.trans hb₂))).trans hc₃)
    · obtain ⟨a, hc₂, hb₃⟩ := hyz; exact ⟨a, hxy.trans hc₂, hb₃⟩
    · exact hxy.trans hyz
  le_antisymm x y hxy hyx := by
    rcases x with ⟨b₁ | c₁⟩ <;> rcases y with ⟨b₂ | c₂⟩
    · exact PosetAmalgam.ext (congrArg Sum.inl (le_antisymm hxy hyx))
    · obtain ⟨a₁, hb₁, hg₁⟩ := hxy; obtain ⟨a₂, hg₂, hb₂⟩ := hyx
      have ha : a₂ ≤ a₁ := f.map_rel_iff.mp (hb₂.trans hb₁)
      exact (c₂.2 ⟨a₁, (le_antisymm (hg₂.trans (g.map_rel_iff.mpr ha)) hg₁).symm⟩).elim
    · obtain ⟨a₁, hg₁, hb₁⟩ := hxy; obtain ⟨a₂, hb₂, hg₂⟩ := hyx
      have ha : a₁ ≤ a₂ := f.map_rel_iff.mp (hb₁.trans hb₂)
      exact (c₁.2 ⟨a₂, (le_antisymm (hg₁.trans (g.map_rel_iff.mpr ha)) hg₂).symm⟩).elim
    · exact PosetAmalgam.ext (congrArg Sum.inr (Subtype.ext (le_antisymm hxy hyx)))

/-- Canonical equivalence between `PosetAmalgam f g` and `B ⊕ {c : C // c ∉ Set.range g}`. -/
def rawEquiv : PosetAmalgam f g ≃ B ⊕ {c : C // c ∉ Set.range g} :=
  ⟨PosetAmalgam.raw, PosetAmalgam.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

lemma rawEquiv_def :
    rawEquiv f g = ⟨PosetAmalgam.raw, PosetAmalgam.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

@[simp, grind =] lemma rawEquiv_apply (x : PosetAmalgam f g) : rawEquiv f g x = x.raw := rfl

@[simp, grind =] lemma rawEquiv_symm_apply (x : B ⊕ {c : C // c ∉ Set.range g}) :
    (rawEquiv f g).symm x = ⟨x⟩ := rfl

/-- `PosetAmalgam f g` is finite whenever `B` and `C` are finite. -/
instance instFinite [Finite B] [Finite C] : Finite (PosetAmalgam f g) :=
  Finite.of_equiv _ (rawEquiv f g).symm

/-- `PosetAmalgam f g` is countable whenever `B` and `C` are countable. -/
instance instCountable [Countable B] [Countable C] : Countable (PosetAmalgam f g) :=
  (rawEquiv f g).injective.countable

/-- `PosetAmalgam f g` is nonempty when `B` is nonempty. -/
instance instNonemptyLeft [hB : Nonempty B] : Nonempty (PosetAmalgam f g) := ⟨⟨.inl hB.some⟩⟩

/-- Left canonical order embedding `B ↪o PosetAmalgam f g`. -/
def inl : B ↪o PosetAmalgam f g :=
  OrderEmbedding.ofMapLEIff (fun b ↦ ⟨.inl b⟩) fun {_ _} ↦ Iff.rfl

lemma inl_def (b : B) : inl f g b = ⟨.inl b⟩ := by simp [inl]

@[simp, grind =] lemma raw_inl (b : B) : (inl f g b).raw = .inl b := by simp [inl]

/-- Right glued order embedding `C ↪o PosetAmalgam f g` identifying `g a` with `inl f g (f a)`. -/
noncomputable def inr : C ↪o PosetAmalgam f g := by
  classical
  refine OrderEmbedding.ofMapLEIff
    (fun c ↦ if hc : c ∈ Set.range g then ⟨.inl (f hc.choose)⟩ else ⟨.inr ⟨c, hc⟩⟩)
    fun {c₁ c₂} ↦ ?_
  by_cases h₁ : c₁ ∈ Set.range g <;> by_cases h₂ : c₂ ∈ Set.range g <;>
    simp only [h₁, h₂, ↓reduceDIte]
  · change f h₁.choose ≤ f h₂.choose ↔ c₁ ≤ c₂
    rw [f.map_rel_iff, ← g.map_rel_iff, h₁.choose_spec, h₂.choose_spec]
  · change (∃ a : A, f h₁.choose ≤ f a ∧ g a ≤ c₂) ↔ c₁ ≤ c₂
    refine ⟨fun ⟨a, hfa, hgc⟩ ↦ ?_, fun hle ↦ ⟨h₁.choose, le_rfl, h₁.choose_spec.symm ▸ hle⟩⟩
    rw [← h₁.choose_spec]; exact (g.map_rel_iff.mpr (f.map_rel_iff.mp hfa)).trans hgc
  · change (∃ a : A, c₁ ≤ g a ∧ f a ≤ f h₂.choose) ↔ c₁ ≤ c₂
    refine ⟨fun ⟨a, hcg, hfa⟩ ↦ ?_, fun hle ↦ ⟨h₂.choose, h₂.choose_spec.symm ▸ hle, le_rfl⟩⟩
    rw [← h₂.choose_spec]; exact hcg.trans (g.map_rel_iff.mpr (f.map_rel_iff.mp hfa))
  · exact Iff.rfl

lemma inr_def (c : C) : inr f g c =
    have := Classical.propDecidable (c ∈ Set.range g)
    if hc : c ∈ Set.range g then ⟨.inl (f hc.choose)⟩ else ⟨.inr ⟨c, hc⟩⟩ := by classical simp [inr]

/-- `PosetAmalgam f g` is nonempty when `C` is nonempty. -/
instance instNonemptyRight [hC : Nonempty C] : Nonempty (PosetAmalgam f g) := ⟨inr f g hC.some⟩

/-- The amalgamation square commutes: `f.trans (inl f g) = g.trans (inr f g)`. -/
theorem trans_inl_eq_trans_inr : f.trans (inl f g) = g.trans (inr f g) := by
  classical ext a; have hc : g a ∈ Set.range g := ⟨a, rfl⟩; simp [inr_def, inl_def, hc]

end Defs
variable {f : A ↪o B} {g : A ↪o C}

/-- On `Set.range g`, the right embedding `inr f g` agrees with `inl f g ∘ f`. -/
@[simp, grind =] theorem inr_apply_g (a : A) : inr f g (g a) = inl f g (f a) :=
  (DFunLike.congr_fun (trans_inl_eq_trans_inr f g) a).symm

/-- Outside `Set.range g`, `inr f g` maps into the right summand. -/
@[simp, grind =] theorem raw_inr_of_notMem {c : C} (hc : c ∉ Set.range g) :
    (inr f g c).raw = .inr ⟨c, hc⟩ := by classical simp [inr_def, hc]

/-- Order comparison `inl f g b ≤ inr f g c` holds iff an element of `A` interpolates. -/
@[simp, grind =] theorem inl_le_inr_iff (b : B) (c : C) :
    inl f g b ≤ inr f g c ↔ ∃ a : A, b ≤ f a ∧ g a ≤ c := by
  classical
  by_cases hc : c ∈ Set.range g
  · obtain ⟨a₀, rfl⟩ := hc; rw [inr_apply_g, OrderEmbedding.le_iff_le]
    exact ⟨fun h ↦ ⟨a₀, h, le_rfl⟩,
      fun ⟨a, hba, hga⟩ ↦ hba.trans (f.map_rel_iff.mpr (g.map_rel_iff.mp hga))⟩
  · simp only [inl_def, inr_def, hc, ↓reduceDIte]; exact Iff.rfl

/-- Order comparison `inr f g c ≤ inl f g b` holds iff an element of `A` interpolates. -/
@[simp, grind =] theorem inr_le_inl_iff (c : C) (b : B) :
    inr f g c ≤ inl f g b ↔ ∃ a : A, c ≤ g a ∧ f a ≤ b := by
  classical
  by_cases hc : c ∈ Set.range g
  · obtain ⟨a₀, rfl⟩ := hc; rw [inr_apply_g, OrderEmbedding.le_iff_le]
    exact ⟨fun h ↦ ⟨a₀, le_rfl, h⟩,
      fun ⟨a, hga, hfb⟩ ↦ (f.map_rel_iff.mpr (g.map_rel_iff.mp hga)).trans hfb⟩
  · simp only [inl_def, inr_def, hc, ↓reduceDIte]; exact Iff.rfl

/-- Strong amalgamation: images of `inl f g` and `inr f g` overlap exclusively along `A`. -/
@[simp, grind =] theorem inl_eq_inr_iff (b : B) (c : C) :
    inl f g b = inr f g c ↔ ∃ a : A, f a = b ∧ g a = c := by
  classical
  by_cases hc : c ∈ Set.range g
  · obtain ⟨a₀, rfl⟩ := hc; rw [inr_apply_g, (inl f g).injective.eq_iff]
    exact ⟨fun h ↦ ⟨a₀, h.symm, rfl⟩, fun ⟨a, hfa, hga⟩ ↦ by rw [← g.injective hga, hfa]⟩
  · refine ⟨fun h ↦ ?_, fun ⟨a, _, hga⟩ ↦ (hc ⟨a, hga⟩).elim⟩
    have hraw := congrArg PosetAmalgam.raw h; rw [raw_inl, raw_inr_of_notMem hc] at hraw; cases hraw

end PosetAmalgam

/-- Strong amalgamation theorem for partially ordered sets across arbitrary universes. -/
theorem exists_strong_amalgamation_poset (f : A ↪o B) (g : A ↪o C) :
    ∃ (D : Type (max u₂ u₃)) (_ : PartialOrder D) (iB : B ↪o D) (iC : C ↪o D),
      f.trans iB = g.trans iC ∧ ∀ (b : B) (c : C), iB b = iC c ↔ ∃ a : A, f a = b ∧ g a = c :=
  ⟨PosetAmalgam f g, inferInstance, PosetAmalgam.inl f g, PosetAmalgam.inr f g,
    PosetAmalgam.trans_inl_eq_trans_inr f g, PosetAmalgam.inl_eq_inr_iff⟩

end PosetAmalgam
end Order

/-! ### 2. Order-Language Bridge and the Fraïssé Class of Finite Partial Orders -/

namespace FirstOrder.Language
namespace order
section Bridge

variable {M : Type u₁} {N : Type u₂}
variable [Language.order.Structure M] [PartialOrder M] [Language.order.OrderedStructure M]
variable [Language.order.Structure N] [PartialOrder N] [Language.order.OrderedStructure N]

/-- Equivalence between `FirstOrder.Language.order` embeddings and order embeddings `M ↪o N`. -/
def embeddingEquivOrderEmbedding : (M ↪[Language.order] N) ≃ (M ↪o N) where
  toFun e := OrderEmbedding.ofMapLEIff e fun {a b} ↦ by
    have h := e.map_rel leSymb ![a, b]
    simpa only [relMap_leSymb, Fin.isValue, Function.comp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] using h
  invFun f :=
    { toEmbedding := f.toEmbedding
      map_fun' := fun h ↦ isEmptyElim h
      map_rel' := fun {_} r xs ↦ by
        cases r
        have hxs : (f.toFun ∘ xs) = ![f (xs 0), f (xs 1)] := by
          ext ⟨i, hi⟩; rcases i with _ | _ | i <;> [rfl; rfl; omega]
        change Structure.RelMap leSymb (f.toFun ∘ xs) ↔ Structure.RelMap leSymb xs
        rw [hxs, relMap_leSymb, relMap_leSymb]; exact f.map_rel_iff }
  left_inv _ := Embedding.ext fun _ ↦ rfl
  right_inv _ := DFunLike.ext _ _ fun _ ↦ rfl

lemma embeddingEquivOrderEmbedding_def (e : M ↪[Language.order] N) (x : M) :
    embeddingEquivOrderEmbedding e x = e x := by simp [embeddingEquivOrderEmbedding]

@[simp, grind =] lemma embeddingEquivOrderEmbedding_apply (e : M ↪[Language.order] N) (x : M) :
    embeddingEquivOrderEmbedding e x = e x := by simp [embeddingEquivOrderEmbedding]

@[simp, grind =] lemma embeddingEquivOrderEmbedding_symm_apply (f : M ↪o N) (x : M) :
    embeddingEquivOrderEmbedding.symm f x = f x := rfl

/-- Equivalence between `FirstOrder.Language.order` isomorphisms and order isomorphisms `M ≃o N`. -/
def equivEquivOrderIso : (M ≃[Language.order] N) ≃ (M ≃o N) where
  toFun e :=
    { toEquiv := e.toEquiv
      map_rel_iff' := fun {a b} ↦ by
        change e a ≤ e b ↔ a ≤ b
        have h := e.map_rel leSymb ![a, b]
        simpa only [relMap_leSymb, Fin.isValue, Function.comp_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one] using h }
  invFun f :=
    { toEquiv := f.toEquiv
      map_fun' := fun h ↦ isEmptyElim h
      map_rel' := fun {_} r xs ↦ by
        cases r
        have hxs : (f.toFun ∘ xs) = ![f (xs 0), f (xs 1)] := by
          ext ⟨i, hi⟩; rcases i with _ | _ | i <;> [rfl; rfl; omega]
        change Structure.RelMap leSymb (f.toFun ∘ xs) ↔ Structure.RelMap leSymb xs
        rw [hxs, relMap_leSymb, relMap_leSymb]; exact f.map_rel_iff }
  left_inv _ := Equiv.ext fun _ ↦ rfl
  right_inv _ := DFunLike.ext _ _ fun _ ↦ rfl

lemma equivEquivOrderIso_def (e : M ≃[Language.order] N) (x : M) :
    equivEquivOrderIso e x = e x := rfl

@[simp, grind =] lemma equivEquivOrderIso_apply (e : M ≃[Language.order] N) (x : M) :
    equivEquivOrderIso e x = e x := rfl

@[simp, grind =] lemma equivEquivOrderIso_symm_apply (f : M ≃o N) (x : M) :
    equivEquivOrderIso.symm f x = f x := rfl

end Bridge
end order

private lemma orderedStructure_of_leOfStructure (M : Type w) [Language.order.Structure M] :
    @Language.OrderedStructure Language.order M _ (Language.order.leOfStructure M) _ :=
  inferInstance

private lemma orderStructure_eq_of_orderedStructure {M : Type w}
    [inst : Language.order.Structure M] [LE M] [Language.order.OrderedStructure M] :
    orderStructure M = inst := by
  rcases inst with ⟨fMap, rMap⟩; dsimp only [orderStructure]; congr
  · funext n f _; exact isEmptyElim f
  · funext n R x; cases R; exact propext (@relMap_leSymb Language.order M _ _ ⟨fMap, rMap⟩ _ x).symm

/-- The class of finite models of `FirstOrder.Language.order.partialOrderTheory` in universe `w` is
a Fraïssé class. -/
theorem isFraisse_finite_partialOrder :
    Language.IsFraisse {M : CategoryTheory.Bundled.{w} Language.order.Structure |
      Finite M ∧ M ⊨ Language.order.partialOrderTheory} where
  is_nonempty := by
    let str : Language.order.Structure (ULift.{w, 0} Unit) := orderStructure (ULift.{w, 0} Unit)
    exact ⟨⟨ULift.{w, 0} Unit, str⟩, inferInstance, inferInstance⟩
  FG M hM := @Structure.FG.of_finite Language.order M _ hM.1
  is_essentially_countable := by
    classical
    let Rep := Σ n : ℕ, Finset (Fin n × Fin n)
    let mkStruct : ∀ {n : ℕ}, Finset (Fin n × Fin n) →
        Language.order.Structure (ULift.{w, 0} (Fin n)) :=
      fun R ↦ { RelMap | .le => fun x ↦ ((x 0).down, (x 1).down) ∈ R }
    let mkQuot : Rep → Quotient (Language.equivSetoid (L := Language.order)) :=
      fun ⟨_, R⟩ ↦ Quotient.mk' ⟨ULift.{w, 0} (Fin _), mkStruct R⟩
    refine (Set.countable_range mkQuot).mono ?_
    rintro _ ⟨M, ⟨hFin, _⟩, rfl⟩
    let ft : Fintype M := Fintype.ofFinite M
    let e : M ≃ Fin ft.card := ft.equivFin
    let R : Finset (Fin ft.card × Fin ft.card) := Finset.univ.filter fun p ↦
      Structure.RelMap (L := Language.order) leSymb ![e.symm p.1, e.symm p.2]
    refine ⟨⟨ft.card, R⟩, Quotient.sound ⟨?_⟩⟩
    let strFin : Language.order.Structure (ULift.{w, 0} (Fin ft.card)) := mkStruct R
    refine
      { toEquiv := Equiv.ulift.trans e.symm, map_fun' := fun f ↦ isEmptyElim f
        map_rel' := fun {_} r xs ↦ by
          cases r
          have hxs : ((Equiv.ulift.trans e.symm) ∘ xs) =
              ![e.symm (xs 0).down, e.symm (xs 1).down] := by
            ext ⟨i, hi⟩; rcases i with _ | _ | i <;> [rfl; rfl; omega]
          change Structure.RelMap (L := Language.order) leSymb ((Equiv.ulift.trans e.symm) ∘ xs) ↔
            ((xs 0).down, (xs 1).down) ∈ R
          rw [hxs]; simp [R] }
  hereditary M hM N hN := by
    have : M ⊨ Language.order.partialOrderTheory := hM.2
    exact ⟨hN.1.finite, Theory.IsUniversal.models_of_embedding hN.2.some⟩
  jointEmbedding M₁ hM₁ M₂ hM₂ := by
    have : M₁ ⊨ Language.order.partialOrderTheory := hM₁.2
    have : M₂ ⊨ Language.order.partialOrderTheory := hM₂.2
    let po₁ : PartialOrder M₁ := Language.order.partialOrderOfModels M₁
    let po₂ : PartialOrder M₂ := Language.order.partialOrderOfModels M₂
    have : Language.order.OrderedStructure M₁ := orderedStructure_of_leOfStructure M₁
    have : Language.order.OrderedStructure M₂ := orderedStructure_of_leOfStructure M₂
    have : Finite M₁ := hM₁.1; have : Finite M₂ := hM₂.1
    let strSum : Language.order.Structure (M₁ ⊕ M₂) := orderStructure (M₁ ⊕ M₂)
    let inlEmb : M₁ ↪o M₁ ⊕ M₂ := OrderEmbedding.ofMapLEIff Sum.inl fun {_ _} ↦ Sum.inl_le_inl_iff
    let inrEmb : M₂ ↪o M₁ ⊕ M₂ := OrderEmbedding.ofMapLEIff Sum.inr fun {_ _} ↦ Sum.inr_le_inr_iff
    exact ⟨⟨M₁ ⊕ M₂, strSum⟩, ⟨inferInstance, inferInstance⟩,
      ⟨order.embeddingEquivOrderEmbedding.symm inlEmb⟩,
      ⟨order.embeddingEquivOrderEmbedding.symm inrEmb⟩⟩
  amalgamation M N P MN MP hM hN hP := by
    have : M ⊨ Language.order.partialOrderTheory := hM.2
    have : N ⊨ Language.order.partialOrderTheory := hN.2
    have : P ⊨ Language.order.partialOrderTheory := hP.2
    let poM : PartialOrder M := Language.order.partialOrderOfModels M
    let poN : PartialOrder N := Language.order.partialOrderOfModels N
    let poP : PartialOrder P := Language.order.partialOrderOfModels P
    have : Language.order.OrderedStructure M := orderedStructure_of_leOfStructure M
    have : Language.order.OrderedStructure N := orderedStructure_of_leOfStructure N
    have : Language.order.OrderedStructure P := orderedStructure_of_leOfStructure P
    have : Finite N := hN.1; have : Finite P := hP.1
    let f : M ↪o N := order.embeddingEquivOrderEmbedding MN
    let g : M ↪o P := order.embeddingEquivOrderEmbedding MP
    let D := Order.PosetAmalgam f g
    let strD : Language.order.Structure D := orderStructure D
    exact ⟨⟨D, strD⟩, order.embeddingEquivOrderEmbedding.symm (Order.PosetAmalgam.inl f g),
      order.embeddingEquivOrderEmbedding.symm (Order.PosetAmalgam.inr f g),
      ⟨inferInstance, inferInstance⟩,
      Embedding.ext fun x ↦ (Order.PosetAmalgam.inr_apply_g (f := f) (g := g) x).symm⟩

end FirstOrder.Language

/-! ### 3. Homogeneous Posets, Strict Order Cuts, and Universal Homogeneous Posets -/

namespace Order

@[ext] private structure PosetCopy (α : Type*) where val : α

private def PosetCopy.equiv (α : Type*) : α ≃ PosetCopy α :=
  ⟨PosetCopy.mk, PosetCopy.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[instance_reducible]
private def PosetCopy.transferPartialOrder {Q : Type u₁} {β : Type u₂} [PartialOrder Q]
    (e : Q ≃ β) : PartialOrder (PosetCopy β) :=
  PartialOrder.lift (fun x : PosetCopy β ↦ e.symm x.val)
    (e.symm.injective.comp fun _ _ h ↦ PosetCopy.ext h)

private def PosetCopy.transferOrderIso {Q : Type u₁} {β : Type u₂} [PartialOrder Q]
    (e : Q ≃ β) : @OrderIso Q (PosetCopy β) _ (PosetCopy.transferPartialOrder e).toLE where
  toEquiv := e.trans (PosetCopy.equiv β)
  map_rel_iff' := by intro a b; change e.symm (e a) ≤ e.symm (e b) ↔ a ≤ b; simp

/-- A partially ordered set `P` is *homogeneous* (or *ultrahomogeneous*) if every pair of order
embeddings `f g : A ↪o P` from a finite partially ordered set `A` is intertwined by a global order
automorphism `e : P ≃o P` satisfying `∀ a : A, e (f a) = g a`. -/
def IsHomogeneousPoset (P : Type*) [PartialOrder P] : Prop :=
  ∀ (A : Type) [PartialOrder A] [Finite A] (f g : A ↪o P), ∃ e : P ≃o P, ∀ a : A, e (f a) = g a

lemma isHomogeneousPoset_def (P : Type*) [PartialOrder P] :
    IsHomogeneousPoset P = ∀ (A : Type) [PartialOrder A] [Finite A] (f g : A ↪o P),
      ∃ e : P ≃o P, ∀ a : A, e (f a) = g a := rfl

@[simp, grind =] lemma isHomogeneousPoset_iff {P : Type*} [PartialOrder P] :
    IsHomogeneousPoset P ↔ ∀ (A : Type) [PartialOrder A] [Finite A] (f g : A ↪o P),
      ∃ e : P ≃o P, ∀ a : A, e (f a) = g a := Iff.rfl

namespace IsHomogeneousPoset
variable {P : Type u} [PartialOrder P]

/-- Universe-polymorphic finite partial-automorphism extension for a homogeneous poset `P`. -/
theorem exists_orderIso_extending (hP : IsHomogeneousPoset P) {A : Type v} [PartialOrder A]
    [Finite A] (f g : A ↪o P) : ∃ e : P ≃o P, ∀ a : A, e (f a) = g a := by
  obtain ⟨n, ⟨eFin⟩⟩ := Finite.exists_equiv_fin A
  let poC : PartialOrder (PosetCopy (Fin n)) := PosetCopy.transferPartialOrder eFin
  let iso : A ≃o PosetCopy (Fin n) := PosetCopy.transferOrderIso eFin
  have hFinC : Finite (PosetCopy (Fin n)) := Finite.of_equiv A iso.toEquiv
  obtain ⟨e, he⟩ := @hP (PosetCopy (Fin n)) poC hFinC
    (iso.symm.toOrderEmbedding.trans f) (iso.symm.toOrderEmbedding.trans g)
  exact ⟨e, fun a ↦ by simpa using he (iso a)⟩

/-- Every order isomorphism between finite subsets of a homogeneous poset extends to `P ≃o P`. -/
theorem exists_orderIso_of_finite_set (hP : IsHomogeneousPoset P) {S T : Set P}
    (hS : S.Finite) (_ : T.Finite) (φ : S ≃o T) : ∃ e : P ≃o P, ∀ x : S, e x = φ x := by
  have : Finite S := hS.to_subtype
  exact hP.exists_orderIso_extending (OrderEmbedding.subtype (· ∈ S))
    (φ.toOrderEmbedding.trans (OrderEmbedding.subtype (· ∈ T)))

/-- Every order isomorphism between finite sets `S T : Finset P` extends to `P ≃o P`. -/
theorem exists_orderIso_of_finset (hP : IsHomogeneousPoset P) {S T : Finset P} (φ : S ≃o T) :
    ∃ e : P ≃o P, ∀ x : S, e x = φ x :=
  hP.exists_orderIso_of_finite_set S.finite_toSet T.finite_toSet φ

end IsHomogeneousPoset
end Order

namespace OrderIso

/-- Order-isomorphic posets are homogeneous simultaneously. -/
theorem isHomogeneousPoset_iff {P : Type u} {Q : Type v}
    [PartialOrder P] [PartialOrder Q] (φ : P ≃o Q) :
    Order.IsHomogeneousPoset P ↔ Order.IsHomogeneousPoset Q := by
  refine ⟨fun hP A _ _ f g ↦ ?_, fun hQ A _ _ f g ↦ ?_⟩
  · obtain ⟨e, he⟩ := hP A (f.trans φ.symm.toOrderEmbedding) (g.trans φ.symm.toOrderEmbedding)
    exact ⟨(φ.symm.trans e).trans φ, fun a ↦ by simpa using congrArg φ (he a)⟩
  · obtain ⟨e, he⟩ := hQ A (f.trans φ.toOrderEmbedding) (g.trans φ.toOrderEmbedding)
    exact ⟨(φ.trans e).trans φ.symm, fun a ↦ by simpa using congrArg φ.symm (he a)⟩

end OrderIso

namespace Order

/-- Reversing the order on `P` preserves `IsHomogeneousPoset`. -/
theorem isHomogeneousPoset_orderDual_iff {P : Type u} [PartialOrder P] :
    IsHomogeneousPoset Pᵒᵈ ↔ IsHomogeneousPoset P :=
  ⟨fun h A _ _ f g ↦ let ⟨e, he⟩ := @h Aᵒᵈ _ _ f.dual g.dual; ⟨e.dual, fun a ↦ he (.toDual a)⟩,
    fun h A _ _ f g ↦ let ⟨e, he⟩ := @h Aᵒᵈ _ _ f.dual g.dual; ⟨e.dual, fun a ↦ he (.toDual a)⟩⟩

/-- Poset homogeneity is equivalent to model-theoretic ultrahomogeneity in
`FirstOrder.Language.order`. -/
theorem isHomogeneousPoset_iff_isUltrahomogeneous {P : Type w} [PartialOrder P]
    [FirstOrder.Language.order.Structure P] [FirstOrder.Language.order.OrderedStructure P] :
    IsHomogeneousPoset P ↔ FirstOrder.Language.order.IsUltrahomogeneous P := by
  refine ⟨fun hP S hS f ↦ ?_, fun hU A _ _ f g ↦ ?_⟩
  · have : Finite S := (S.fg_iff_structure_fg.1 hS).finite
    let ι₀ : S ↪o P := FirstOrder.Language.order.embeddingEquivOrderEmbedding S.subtype
    let f₀ : S ↪o P := FirstOrder.Language.order.embeddingEquivOrderEmbedding f
    obtain ⟨e, he⟩ := hP.exists_orderIso_extending ι₀ f₀
    refine ⟨FirstOrder.Language.order.equivEquivOrderIso.symm e,
      FirstOrder.Language.Embedding.ext fun x ↦ ?_⟩
    simpa [ι₀, f₀] using (he x).symm
  · let strA : FirstOrder.Language.order.Structure A := FirstOrder.Language.orderStructure A
    let f' : A ↪[FirstOrder.Language.order] P :=
      FirstOrder.Language.order.embeddingEquivOrderEmbedding.symm f
    let g' : A ↪[FirstOrder.Language.order] P :=
      FirstOrder.Language.order.embeddingEquivOrderEmbedding.symm g
    have hFG_A : FirstOrder.Language.Structure.FG FirstOrder.Language.order A :=
      FirstOrder.Language.Structure.FG.of_finite
    obtain ⟨e', he'⟩ := hU f'.toHom.range (hFG_A.range f'.toHom)
      (g'.comp f'.equivRange.symm.toEmbedding)
    refine ⟨FirstOrder.Language.order.equivEquivOrderIso e', fun a ↦ ?_⟩
    have ha := DFunLike.congr_fun he' (f'.equivRange a)
    simpa [f', g', FirstOrder.Language.Embedding.equivRange_apply] using ha.symm

/-- A pair `(L, U)` of subsets of `F : Finset P` is a *strict order cut* of `F` if `L ⊆ F` is
downward closed in `F`, `U ⊆ F` is upward closed in `F`, and `a < b` for all `a ∈ L` and `b ∈ U`. -/
def IsStrictOrderCut {P : Type*} [PartialOrder P] (F L U : Finset P) : Prop :=
  L ⊆ F ∧ U ⊆ F ∧ (∀ x ∈ F, ∀ y ∈ L, x ≤ y → x ∈ L) ∧
    (∀ x ∈ U, ∀ y ∈ F, x ≤ y → y ∈ U) ∧ (∀ a ∈ L, ∀ b ∈ U, a < b)

lemma isStrictOrderCut_def {P : Type*} [PartialOrder P] (F L U : Finset P) :
    IsStrictOrderCut F L U = (L ⊆ F ∧ U ⊆ F ∧ (∀ x ∈ F, ∀ y ∈ L, x ≤ y → x ∈ L) ∧
      (∀ x ∈ U, ∀ y ∈ F, x ≤ y → y ∈ U) ∧ (∀ a ∈ L, ∀ b ∈ U, a < b)) := rfl

@[simp, grind =] lemma isStrictOrderCut_iff {P : Type*} [PartialOrder P] {F L U : Finset P} :
    IsStrictOrderCut F L U ↔ L ⊆ F ∧ U ⊆ F ∧ (∀ x ∈ F, ∀ y ∈ L, x ≤ y → x ∈ L) ∧
      (∀ x ∈ U, ∀ y ∈ F, x ≤ y → y ∈ U) ∧ (∀ a ∈ L, ∀ b ∈ U, a < b) := Iff.rfl

/-- A partially ordered set `P` satisfies the *finite cut-extension property* if every strict order
cut `(L, U)` of every finite subset `F : Finset P` is realized by an element `z ∉ F`. -/
def HasFiniteCutExtension (P : Type*) [PartialOrder P] : Prop :=
  ∀ ⦃F L U : Finset P⦄, IsStrictOrderCut F L U →
    ∃ z ∉ F, ∀ x ∈ F, (x ≤ z ↔ x ∈ L) ∧ (z ≤ x ↔ x ∈ U)

lemma hasFiniteCutExtension_def (P : Type*) [PartialOrder P] :
    HasFiniteCutExtension P = ∀ ⦃F L U : Finset P⦄, IsStrictOrderCut F L U →
      ∃ z ∉ F, ∀ x ∈ F, (x ≤ z ↔ x ∈ L) ∧ (z ≤ x ↔ x ∈ U) := rfl

@[simp, grind =] lemma hasFiniteCutExtension_iff {P : Type*} [PartialOrder P] :
    HasFiniteCutExtension P ↔ ∀ ⦃F L U : Finset P⦄, IsStrictOrderCut F L U →
      ∃ z ∉ F, ∀ x ∈ F, (x ≤ z ↔ x ∈ L) ∧ (z ≤ x ↔ x ∈ U) := Iff.rfl

/-- A partially ordered set `P` is a *countable universal homogeneous poset* if `P` is countable,
embeds every finite partially ordered set, and extends every pair of order embeddings from a finite
partially ordered set to a global order automorphism of `P`. -/
def IsUniversalHomogeneousPoset (P : Type*) [PartialOrder P] : Prop :=
  Countable P ∧ (∀ (Q : Type) [PartialOrder Q] [Finite Q], Nonempty (Q ↪o P)) ∧
    ∀ (A : Type) [PartialOrder A] [Finite A] (f g : A ↪o P), ∃ e : P ≃o P, ∀ a : A, e (f a) = g a

lemma isUniversalHomogeneousPoset_def (P : Type*) [PartialOrder P] :
    IsUniversalHomogeneousPoset P =
      (Countable P ∧ (∀ (Q : Type) [PartialOrder Q] [Finite Q], Nonempty (Q ↪o P)) ∧
        ∀ (A : Type) [PartialOrder A] [Finite A] (f g : A ↪o P),
          ∃ e : P ≃o P, ∀ a : A, e (f a) = g a) := rfl

@[simp, grind =] lemma isUniversalHomogeneousPoset_iff {P : Type*} [PartialOrder P] :
    IsUniversalHomogeneousPoset P ↔
      Countable P ∧ (∀ (Q : Type) [PartialOrder Q] [Finite Q], Nonempty (Q ↪o P)) ∧
        ∀ (A : Type) [PartialOrder A] [Finite A] (f g : A ↪o P),
          ∃ e : P ≃o P, ∀ a : A, e (f a) = g a := Iff.rfl

/-- Equivalent formulation of `IsUniversalHomogeneousPoset` in terms of `IsHomogeneousPoset`. -/
theorem isUniversalHomogeneousPoset_iff_isHomogeneousPoset {P : Type*} [PartialOrder P] :
    IsUniversalHomogeneousPoset P ↔
      Countable P ∧ (∀ (Q : Type) [PartialOrder Q] [Finite Q], Nonempty (Q ↪o P)) ∧
        IsHomogeneousPoset P := Iff.rfl

namespace IsUniversalHomogeneousPoset
variable {P : Type u} [PartialOrder P]

/-- Every countable universal homogeneous poset is countable. -/
theorem countable (hP : IsUniversalHomogeneousPoset P) : Countable P := hP.1

/-- Every countable universal homogeneous poset is homogeneous. -/
theorem isHomogeneousPoset (hP : IsUniversalHomogeneousPoset P) : IsHomogeneousPoset P := hP.2.2

/-- Universe-polymorphic finite universality: every finite poset `Q` embeds into `P`. -/
theorem nonempty_orderEmbedding (hP : IsUniversalHomogeneousPoset P) (Q : Type v)
    [PartialOrder Q] [Finite Q] : Nonempty (Q ↪o P) := by
  obtain ⟨n, ⟨eFin⟩⟩ := Finite.exists_equiv_fin Q
  let poC : PartialOrder (PosetCopy (Fin n)) := PosetCopy.transferPartialOrder eFin
  let iso : Q ≃o PosetCopy (Fin n) := PosetCopy.transferOrderIso eFin
  have hFinC : Finite (PosetCopy (Fin n)) := Finite.of_equiv Q iso.toEquiv
  exact ⟨iso.toOrderEmbedding.trans (@hP.2.1 (PosetCopy (Fin n)) poC hFinC).some⟩

/-- Universe-polymorphic finite partial-automorphism extension for `IsUniversalHomogeneousPoset`. -/
theorem exists_orderIso_extending (hP : IsUniversalHomogeneousPoset P) {A : Type v}
    [PartialOrder A] [Finite A] (f g : A ↪o P) : ∃ e : P ≃o P, ∀ a : A, e (f a) = g a :=
  hP.isHomogeneousPoset.exists_orderIso_extending f g

/-- Universe-polymorphic finite poset extension property: given `f : A ↪o B` between finite posets
and `g : A ↪o P`, there exists `h : B ↪o P` extending `g` along `f`. -/
theorem exists_orderEmbedding_extending (hP : IsUniversalHomogeneousPoset P)
    {A : Type u₁} {B : Type u₂} [PartialOrder A] [PartialOrder B] [Finite A] [Finite B]
    (f : A ↪o B) (g : A ↪o P) : ∃ h : B ↪o P, ∀ a : A, h (f a) = g a := by
  obtain ⟨j⟩ := hP.nonempty_orderEmbedding B
  obtain ⟨e, he⟩ := hP.exists_orderIso_extending (f.trans j) g
  exact ⟨j.trans e.toOrderEmbedding, he⟩

end IsUniversalHomogeneousPoset
end Order

namespace OrderIso

/-- Order-isomorphic posets satisfy `Order.IsUniversalHomogeneousPoset` simultaneously. -/
theorem isUniversalHomogeneousPoset_iff {P : Type u} {Q : Type v}
    [PartialOrder P] [PartialOrder Q] (φ : P ≃o Q) :
    Order.IsUniversalHomogeneousPoset P ↔ Order.IsUniversalHomogeneousPoset Q := by
  rw [Order.isUniversalHomogeneousPoset_iff_isHomogeneousPoset,
    Order.isUniversalHomogeneousPoset_iff_isHomogeneousPoset]
  refine ⟨fun ⟨hC, hU, hH⟩ ↦ ?_, fun ⟨hC, hU, hH⟩ ↦ ?_⟩
  · have : Countable P := hC
    exact ⟨φ.symm.injective.countable,
      fun Z _ _ ↦ ⟨(hU Z).some.trans φ.toOrderEmbedding⟩, φ.isHomogeneousPoset_iff.mp hH⟩
  · have : Countable Q := hC
    exact ⟨φ.injective.countable,
      fun Z _ _ ↦ ⟨(hU Z).some.trans φ.symm.toOrderEmbedding⟩, φ.isHomogeneousPoset_iff.mpr hH⟩

end OrderIso

namespace Order

/-- Reversing the order on `P` preserves `IsUniversalHomogeneousPoset`. -/
theorem isUniversalHomogeneousPoset_orderDual_iff {P : Type u} [PartialOrder P] :
    IsUniversalHomogeneousPoset Pᵒᵈ ↔ IsUniversalHomogeneousPoset P := by
  rw [isUniversalHomogeneousPoset_iff_isHomogeneousPoset,
    isUniversalHomogeneousPoset_iff_isHomogeneousPoset, isHomogeneousPoset_orderDual_iff]
  refine ⟨fun ⟨hC, hU, hH⟩ ↦ ?_, fun ⟨hC, hU, hH⟩ ↦ ?_⟩
  · have : Countable Pᵒᵈ := hC
    exact ⟨OrderDual.toDual.injective.countable, fun Q _ _ ↦ ⟨(@hU Qᵒᵈ _ _).some.dual⟩, hH⟩
  · have : Countable P := hC
    exact ⟨OrderDual.ofDual.injective.countable, fun Q _ _ ↦ ⟨(@hU Qᵒᵈ _ _).some.dual⟩, hH⟩

/-! ### 4. Concrete Carrier `UniversalHomogeneousPoset` and Fraïssé Characterizations -/

section ConcreteUniversalPoset
open FirstOrder FirstOrder.Language

private abbrev FinitePosetClass : Set (CategoryTheory.Bundled.{w} Language.order.Structure) :=
  {M | Finite M ∧ M ⊨ Language.order.partialOrderTheory}

private instance instIsFraisseFinitePosetClass : Language.IsFraisse FinitePosetClass.{w} :=
  Language.isFraisse_finite_partialOrder

private lemma sub_relMap_leSymb_iff {M : Type w} [Language.order.Structure M]
    {S : Language.order.Substructure M} (x y : S) :
    Structure.RelMap (L := Language.order) (M := S) leSymb ![x, y] ↔
      Structure.RelMap (L := Language.order) (M := M) leSymb ![x.1, y.1] := by
  have hxy : (S.subtype ∘ ![x, y]) = ![x.1, y.1] := by
    ext ⟨i, hi⟩; rcases i with _ | _ | i <;> [rfl; rfl; omega]
  change Structure.RelMap (L := Language.order) (M := M) leSymb (S.subtype ∘ ![x, y]) ↔ _; rw [hxy]

private lemma models_partialOrderTheory_of_age_subset {M : Type w} [Language.order.Structure M]
    (hage : Language.order.age M ⊆ FinitePosetClass.{w}) :
    M ⊨ Language.order.partialOrderTheory := by
  classical
  let cl : Finset M → Language.order.Substructure M :=
    fun s ↦ Language.Substructure.closure Language.order (s : Set M)
  have hsub : ∀ s : Finset M, (cl s) ⊨ Language.order.partialOrderTheory := fun s ↦
    (hage (Language.age.fg_substructure (Language.Substructure.fg_closure s.finite_toSet))).2
  let poM : PartialOrder M :=
    { le := fun a b ↦ Structure.RelMap (L := Language.order) leSymb ![a, b]
      le_refl := fun a ↦ by
        let poS := @Language.partialOrderOfModels Language.order (cl {a}) _ _ (hsub {a})
        have ha : a ∈ cl {a} := Language.Substructure.subset_closure (by simp)
        exact (sub_relMap_leSymb_iff ⟨a, ha⟩ ⟨a, ha⟩).mp (@le_refl _ poS.toPreorder ⟨a, ha⟩)
      le_trans := fun a b c hab hbc ↦ by
        let poS := @Language.partialOrderOfModels Language.order (cl {a, b, c}) _ _ (hsub {a, b, c})
        have ha : a ∈ cl {a, b, c} := Language.Substructure.subset_closure (by simp)
        have hb : b ∈ cl {a, b, c} := Language.Substructure.subset_closure (by simp)
        have hc : c ∈ cl {a, b, c} := Language.Substructure.subset_closure (by simp)
        exact (sub_relMap_leSymb_iff ⟨a, ha⟩ ⟨c, hc⟩).mp
          (@le_trans _ poS.toPreorder ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩
            ((sub_relMap_leSymb_iff ⟨a, ha⟩ ⟨b, hb⟩).mpr hab)
            ((sub_relMap_leSymb_iff ⟨b, hb⟩ ⟨c, hc⟩).mpr hbc))
      le_antisymm := fun a b hab hba ↦ by
        let poS := @Language.partialOrderOfModels Language.order (cl {a, b}) _ _ (hsub {a, b})
        have ha : a ∈ cl {a, b} := Language.Substructure.subset_closure (by simp)
        have hb : b ∈ cl {a, b} := Language.Substructure.subset_closure (by simp)
        exact congrArg Subtype.val (@le_antisymm _ poS ⟨a, ha⟩ ⟨b, hb⟩
          ((sub_relMap_leSymb_iff ⟨a, ha⟩ ⟨b, hb⟩).mpr hab)
          ((sub_relMap_leSymb_iff ⟨b, hb⟩ ⟨a, ha⟩).mpr hba)) }
  exact @Language.model_partialOrder Language.order M _ _ poM
    (Language.orderedStructure_of_leOfStructure M)

/-- Equivalence between `IsUniversalHomogeneousPoset` and `FirstOrder.Language.IsFraisseLimit` of
the class of finite partial orders in universe `w`. -/
theorem isUniversalHomogeneousPoset_iff_isFraisseLimit {P : Type w} [PartialOrder P]
    [Language.order.Structure P] [Language.order.OrderedStructure P] :
    IsUniversalHomogeneousPoset P ↔ ∃ (_ : Countable P), Language.IsFraisseLimit
      {M : CategoryTheory.Bundled.{w} Language.order.Structure |
        Finite M ∧ M ⊨ Language.order.partialOrderTheory} P := by
  rw [isUniversalHomogeneousPoset_iff_isHomogeneousPoset, isHomogeneousPoset_iff_isUltrahomogeneous]
  refine ⟨fun ⟨hC, hU, hUltra⟩ ↦ ⟨hC, ⟨hUltra, ?_⟩⟩,
    fun ⟨hC, hFL⟩ ↦ ⟨hC, fun Q _ _ ↦ ?_, hFL.ultrahomogeneous⟩⟩
  · have hUniv : IsUniversalHomogeneousPoset P :=
      isUniversalHomogeneousPoset_iff_isHomogeneousPoset.mpr
        ⟨hC, hU, isHomogeneousPoset_iff_isUltrahomogeneous.mpr hUltra⟩
    ext M
    refine ⟨fun ⟨hFG, ⟨e⟩⟩ ↦ ⟨hFG.finite, Theory.IsUniversal.models_of_embedding e⟩,
      fun ⟨hFin, hMod⟩ ↦ ?_⟩
    have : M ⊨ Language.order.partialOrderTheory := hMod
    let poM : PartialOrder M := Language.order.partialOrderOfModels M
    have : Language.order.OrderedStructure M := Language.orderedStructure_of_leOfStructure M
    exact ⟨@Language.Structure.FG.of_finite Language.order M _ hFin,
      ⟨Language.order.embeddingEquivOrderEmbedding.symm (hUniv.nonempty_orderEmbedding M).some⟩⟩
  · let poUp : PartialOrder (PosetCopy (ULift.{w, 0} Q)) :=
      PosetCopy.transferPartialOrder Equiv.ulift.symm
    let isoUp : Q ≃o PosetCopy (ULift.{w, 0} Q) := PosetCopy.transferOrderIso Equiv.ulift.symm
    let strUp : Language.order.Structure (PosetCopy (ULift.{w, 0} Q)) :=
      Language.orderStructure (PosetCopy (ULift.{w, 0} Q))
    have hFinUp : Finite (PosetCopy (ULift.{w, 0} Q)) := Finite.of_equiv Q isoUp.toEquiv
    have hmem : (⟨PosetCopy (ULift.{w, 0} Q), strUp⟩ :
        CategoryTheory.Bundled.{w} Language.order.Structure) ∈ Language.order.age P :=
      hFL.age.symm ▸ ⟨hFinUp, inferInstance⟩
    exact ⟨isoUp.toOrderEmbedding.trans
      (Language.order.embeddingEquivOrderEmbedding hmem.2.some)⟩

/-- Existence of a countable Fraïssé limit of the class of finite partial orders in `Type`. -/
theorem exists_isUniversalHomogeneousPoset :
    ∃ (U : Type) (_ : PartialOrder U) (_ : Countable U), IsUniversalHomogeneousPoset U ∧
      @Language.IsFraisseLimit Language.order
        {M : CategoryTheory.Bundled.{0} Language.order.Structure |
          Finite M ∧ M ⊨ Language.order.partialOrderTheory}
        U (Language.orderStructure U) inferInstance ‹Countable U› := by
  let U_bun := Language.fraisseLimit Language.order FinitePosetClass.{0}
  let U : Type := U_bun.α
  let strRaw : Language.order.Structure U := U_bun.str
  have hMod : U ⊨ Language.order.partialOrderTheory :=
    models_partialOrderTheory_of_age_subset (Language.fraisseLimit_age (L := Language.order)).le
  let poU : PartialOrder U := Language.order.partialOrderOfModels U
  have hOrdRaw : @Language.OrderedStructure Language.order U _ poU.toLE strRaw :=
    Language.orderedStructure_of_leOfStructure U
  have hCnt : Countable U := Language.instCountableFraisseLimit
  have hStrEq : @Language.orderStructure U poU.toLE = strRaw :=
    @Language.orderStructure_eq_of_orderedStructure U strRaw poU.toLE hOrdRaw
  have hFL : @Language.IsFraisseLimit Language.order FinitePosetClass.{0} U
      (@Language.orderStructure U poU.toLE) inferInstance hCnt :=
    hStrEq.symm ▸ (Language.isFraisseLimit_fraisseLimit :
      Language.IsFraisseLimit FinitePosetClass.{0} U_bun)
  exact ⟨U, poU, hCnt, (@isUniversalHomogeneousPoset_iff_isFraisseLimit.{0} U poU
    (@Language.orderStructure U poU.toLE)
    (@Language.orderedStructure_orderStructure U poU.toLE)).mpr ⟨hCnt, hFL⟩, hFL⟩

/-- Canonical countable universal homogeneous partially ordered set, realized via the countable
Fraïssé limit of finite partial orders in `FirstOrder.Language.order`. -/
noncomputable def UniversalHomogeneousPoset : Type := exists_isUniversalHomogeneousPoset.choose

namespace UniversalHomogeneousPoset
/-- Partial order structure on `UniversalHomogeneousPoset`. -/
noncomputable instance instPartialOrder : PartialOrder UniversalHomogeneousPoset :=
  exists_isUniversalHomogeneousPoset.choose_spec.choose

/-- `UniversalHomogeneousPoset` is countable. -/
instance instCountable : Countable UniversalHomogeneousPoset :=
  exists_isUniversalHomogeneousPoset.choose_spec.choose_spec.choose

/-- Canonical `FirstOrder.Language.order` structure on `UniversalHomogeneousPoset`. -/
noncomputable instance instOrderStructure : Language.order.Structure UniversalHomogeneousPoset :=
  Language.orderStructure UniversalHomogeneousPoset

/-- Compatibility of `leSymb` with `≤` on `UniversalHomogeneousPoset`. -/
instance instOrderedStructure : Language.order.OrderedStructure UniversalHomogeneousPoset :=
  Language.orderedStructure_orderStructure UniversalHomogeneousPoset
end UniversalHomogeneousPoset

/-- `UniversalHomogeneousPoset` is a countable universal homogeneous poset. -/
theorem isUniversalHomogeneousPoset_universalHomogeneousPoset :
    IsUniversalHomogeneousPoset UniversalHomogeneousPoset :=
  exists_isUniversalHomogeneousPoset.choose_spec.choose_spec.choose_spec.1

/-- `UniversalHomogeneousPoset` is a Fraïssé limit of finite partial orders in `Language.order`. -/
theorem isFraisseLimit_universalHomogeneousPoset :
    Language.IsFraisseLimit {M : CategoryTheory.Bundled.{0} Language.order.Structure |
      Finite M ∧ M ⊨ Language.order.partialOrderTheory} UniversalHomogeneousPoset :=
  exists_isUniversalHomogeneousPoset.choose_spec.choose_spec.choose_spec.2

/-- `UniversalHomogeneousPoset` is ultrahomogeneous in `FirstOrder.Language.order`. -/
theorem isUltrahomogeneous_universalHomogeneousPoset :
    Language.order.IsUltrahomogeneous UniversalHomogeneousPoset :=
  isFraisseLimit_universalHomogeneousPoset.ultrahomogeneous

/-- `UniversalHomogeneousPoset` has internal Scott rank `1` in `FirstOrder.Language.order`. -/
theorem internalScottRank_universalHomogeneousPoset :
    TauCeti.internalScottRank (L := Language.order) UniversalHomogeneousPoset = 1 :=
  isFraisseLimit_universalHomogeneousPoset.internalScottRank_eq_one

end ConcreteUniversalPoset

/-! ### 5. Cut-Extension Characterization, Universality, Uniqueness, and Structural Properties -/

section CutExtensionAndProperties

@[ext] private structure CutOnePointExt {P : Type u} [PartialOrder P] (F : Finset P) : Type u where
  raw : F ⊕ PUnit

@[instance_reducible]
private def cutOnePointPartialOrder {P : Type u} [PartialOrder P] {F L U : Finset P}
    (hcut : IsStrictOrderCut F L U) : PartialOrder (CutOnePointExt F) where
  le x y := match x.raw, y.raw with
    | .inl a, .inl b => (a : P) ≤ b
    | .inl a, .inr _ => (a : P) ∈ L
    | .inr _, .inl b => (b : P) ∈ U
    | .inr _, .inr _ => True
  le_refl x := by rcases x with ⟨a | _⟩; exacts [le_refl (a : P), trivial]
  le_trans x y z hxy hyz := by
    rcases x with ⟨a | _⟩ <;> rcases y with ⟨b | _⟩ <;> rcases z with ⟨c | _⟩
    · exact hxy.trans hyz
    · exact hcut.2.2.1 a a.2 b hyz hxy
    · exact (hcut.2.2.2.2 a hxy c hyz).le
    · trivial
    · exact hcut.2.2.2.1 b hxy c c.2 hyz
    · exact False.elim (lt_irrefl (b : P) (hcut.2.2.2.2 b hyz b hxy))
    · exact hyz
    · trivial
  le_antisymm x y hxy hyx := by
    rcases x with ⟨a | ⟨⟩⟩ <;> rcases y with ⟨b | ⟨⟩⟩
    · exact CutOnePointExt.ext (congrArg Sum.inl (Subtype.ext (le_antisymm hxy hyx)))
    · exact False.elim (lt_irrefl (a : P) (hcut.2.2.2.2 a hxy a hyx))
    · exact False.elim (lt_irrefl (b : P) (hcut.2.2.2.2 b hyx b hxy))
    · rfl

namespace IsUniversalHomogeneousPoset
variable {P : Type u} [PartialOrder P]

/-- Every countable universal homogeneous poset satisfies the finite cut-extension property. -/
theorem hasFiniteCutExtension (hP : IsUniversalHomogeneousPoset P) : HasFiniteCutExtension P := by
  intro F L U hcut
  let poB : PartialOrder (CutOnePointExt F) := cutOnePointPartialOrder hcut
  have hFinB : Finite (CutOnePointExt F) :=
    Finite.of_equiv (F ⊕ PUnit) ⟨CutOnePointExt.mk, CutOnePointExt.raw, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let f : @OrderEmbedding F (CutOnePointExt F) _ poB.toLE :=
    ⟨⟨fun a ↦ ⟨.inl a⟩, fun _ _ h ↦ Sum.inl.inj (congrArg CutOnePointExt.raw h)⟩, Iff.rfl⟩
  let g : F ↪o P := OrderEmbedding.subtype (· ∈ F)
  obtain ⟨h, hh⟩ := @exists_orderEmbedding_extending P _ hP F (CutOnePointExt F) _ poB _ hFinB f g
  refine ⟨h ⟨.inr ⟨⟩⟩, fun hmem ↦ ?_, fun x hx ↦ ?_⟩
  · have hcontra : h (f ⟨h ⟨.inr ⟨⟩⟩, hmem⟩) = h ⟨.inr ⟨⟩⟩ := hh ⟨h ⟨.inr ⟨⟩⟩, hmem⟩
    cases congrArg CutOnePointExt.raw (h.injective hcontra)
  · have hxeq : h (f ⟨x, hx⟩) = x := hh ⟨x, hx⟩
    exact ⟨by (conv_lhs => rw [← hxeq]); exact h.map_rel_iff,
      by (conv_lhs => rw [← hxeq]); exact h.map_rel_iff⟩

end IsUniversalHomogeneousPoset

private lemma nonempty_of_hasFiniteCutExtension {P : Type u} [PartialOrder P]
    (hcut : HasFiniteCutExtension P) : Nonempty P :=
  let ⟨z, _, _⟩ := hcut (F := ∅) (L := ∅) (U := ∅) (by simp [IsStrictOrderCut]); ⟨z⟩

private lemma isExtensionPair_of_hasFiniteCutExtension {Q : Type u₁} {P : Type u₂}
    [PartialOrder Q] [PartialOrder P]
    [FirstOrder.Language.order.Structure Q] [FirstOrder.Language.order.OrderedStructure Q]
    [FirstOrder.Language.order.Structure P] [FirstOrder.Language.order.OrderedStructure P]
    (hcut : HasFiniteCutExtension P) : FirstOrder.Language.order.IsExtensionPair Q P := by
  classical
  rw [FirstOrder.Language.isExtensionPair_iff_exists_embedding_closure_singleton_sup]
  intro S hS_fg φ q
  have hS_fin : (S : Set Q).Finite := (S.fg_iff_structure_fg.1 hS_fg).finite
  let φ₀ : S ↪o P := FirstOrder.Language.order.embeddingEquivOrderEmbedding φ
  let T : FirstOrder.Language.order.Substructure Q :=
    FirstOrder.Language.Substructure.closure FirstOrder.Language.order ({q} : Set Q) ⊔ S
  have hT_le : ∀ x ∈ T, x = q ∨ x ∈ S := by
    let T' : FirstOrder.Language.order.Substructure Q :=
      ⟨insert q (S : Set Q), fun f ↦ isEmptyElim f⟩
    have hle : T ≤ T' := sup_le (FirstOrder.Language.Substructure.closure_le.mpr
      (Set.singleton_subset_iff.mpr (Set.mem_insert q _))) (Set.subset_insert q _)
    exact fun x hx ↦ Set.mem_insert_iff.mp (hle hx)
  by_cases hqS : q ∈ S
  · have hTS : T ≤ S := sup_le (FirstOrder.Language.Substructure.closure_le.mpr
      (Set.singleton_subset_iff.mpr hqS)) le_rfl
    exact ⟨φ.comp (FirstOrder.Language.Substructure.inclusion hTS),
      FirstOrder.Language.Embedding.ext fun _ ↦ rfl⟩
  · let ftS : Fintype S := @Fintype.ofFinite S hS_fin.to_subtype
    let SF : Finset S := ftS.elems
    have hSF : ∀ s : S, s ∈ SF := fun s ↦ @Finset.mem_univ S ftS s
    let F : Finset P := SF.image φ₀
    let L : Finset P := (SF.filter fun s : S ↦ (s : Q) ≤ q).image φ₀
    let U : Finset P := (SF.filter fun s : S ↦ q ≤ (s : Q)).image φ₀
    have hStrict : IsStrictOrderCut F L U := by
      refine ⟨Finset.image_subset_image (Finset.filter_subset _ _),
        Finset.image_subset_image (Finset.filter_subset _ _), ?_, ?_, ?_⟩
      · intro x hx y hy hle
        obtain ⟨s₁, hs₁, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨s₂, hs₂, rfl⟩ := Finset.mem_image.mp hy
        rw [Finset.mem_filter] at hs₂
        have hs₁₂ : (s₁ : Q) ≤ s₂ := Subtype.coe_le_coe.mpr (φ₀.map_rel_iff.mp hle)
        exact Finset.mem_image.mpr ⟨s₁, Finset.mem_filter.mpr ⟨hs₁, hs₁₂.trans hs₂.2⟩, rfl⟩
      · intro x hx y hy hle
        obtain ⟨s₁, hs₁, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨s₂, hs₂, rfl⟩ := Finset.mem_image.mp hy
        rw [Finset.mem_filter] at hs₁
        have hs₁₂ : (s₁ : Q) ≤ s₂ := Subtype.coe_le_coe.mpr (φ₀.map_rel_iff.mp hle)
        exact Finset.mem_image.mpr ⟨s₂, Finset.mem_filter.mpr ⟨hs₂, hs₁.2.trans hs₁₂⟩, rfl⟩
      · intro a ha b hb
        obtain ⟨s₁, hs₁, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨s₂, hs₂, rfl⟩ := Finset.mem_image.mp hb
        rw [Finset.mem_filter] at hs₁ hs₂
        have hle : s₁ ≤ s₂ := Subtype.coe_le_coe.mp (hs₁.2.trans hs₂.2)
        have hne : s₁ ≠ s₂ := fun heq ↦ by subst heq; exact hqS (le_antisymm hs₂.2 hs₁.2 ▸ s₁.2)
        exact φ₀.strictMono (lt_of_le_of_ne hle hne)
    obtain ⟨z, _, hzCut⟩ := hcut hStrict
    let ψFun : T → P := fun t ↦ if ht : (t : Q) ∈ S then φ₀ ⟨t.1, ht⟩ else z
    have hψ_le : ∀ t₁ t₂ : T, ψFun t₁ ≤ ψFun t₂ ↔ (t₁ : Q) ≤ t₂ := fun t₁ t₂ ↦ by
      have ht₁ : t₁.1 = q ∨ t₁.1 ∈ S := hT_le t₁.1 t₁.2
      have ht₂ : t₂.1 = q ∨ t₂.1 ∈ S := hT_le t₂.1 t₂.2
      dsimp only [ψFun]; split_ifs with h₁ h₂ h₂
      · exact φ₀.map_rel_iff
      · rw [ht₂.resolve_right h₂, (hzCut _ (Finset.mem_image_of_mem φ₀ (hSF ⟨t₁.1, h₁⟩))).1]
        refine ⟨fun hL ↦ ?_, fun hle ↦ Finset.mem_image.mpr
          ⟨⟨t₁.1, h₁⟩, Finset.mem_filter.mpr ⟨hSF _, hle⟩, rfl⟩⟩
        obtain ⟨s, hs, hsEq⟩ := Finset.mem_image.mp hL
        obtain rfl : s = ⟨t₁.1, h₁⟩ := φ₀.injective hsEq; exact (Finset.mem_filter.mp hs).2
      · rw [ht₁.resolve_right h₁, (hzCut _ (Finset.mem_image_of_mem φ₀ (hSF ⟨t₂.1, h₂⟩))).2]
        refine ⟨fun hU ↦ ?_, fun hle ↦ Finset.mem_image.mpr
          ⟨⟨t₂.1, h₂⟩, Finset.mem_filter.mpr ⟨hSF _, hle⟩, rfl⟩⟩
        obtain ⟨s, hs, hsEq⟩ := Finset.mem_image.mp hU
        obtain rfl : s = ⟨t₂.1, h₂⟩ := φ₀.injective hsEq; exact (Finset.mem_filter.mp hs).2
      · rw [ht₁.resolve_right h₁, ht₂.resolve_right h₂]; exact iff_of_true (le_refl z) (le_refl q)
    let ψ₀ : T ↪o P := OrderEmbedding.ofMapLEIff ψFun fun {a b} ↦ hψ_le a b
    refine ⟨FirstOrder.Language.order.embeddingEquivOrderEmbedding.symm ψ₀,
      FirstOrder.Language.Embedding.ext fun x ↦ ?_⟩
    simp [ψ₀, ψFun, φ₀, x.2, FirstOrder.Language.Substructure.inclusion]

private def emptyFGEquiv_order (Q : Type u₁) (P : Type u₂)
    [FirstOrder.Language.order.Structure Q] [FirstOrder.Language.order.Structure P] :
    FirstOrder.Language.order.FGEquiv Q P :=
  let hbotQ : ∀ x : (⊥ : FirstOrder.Language.order.Substructure Q), False := fun x ↦
    (bot_le (a := (⟨∅, fun f ↦ isEmptyElim f⟩ : FirstOrder.Language.order.Substructure Q))) x.2
  let hbotP : ∀ y : (⊥ : FirstOrder.Language.order.Substructure P), False := fun y ↦
    (bot_le (a := (⟨∅, fun f ↦ isEmptyElim f⟩ : FirstOrder.Language.order.Substructure P))) y.2
  ⟨⟨⊥, ⊥,
    { toEquiv := ⟨fun x ↦ (hbotQ x).elim, fun y ↦ (hbotP y).elim,
        fun x ↦ (hbotQ x).elim, fun y ↦ (hbotP y).elim⟩
      map_fun' := fun f ↦ isEmptyElim f
      map_rel' := fun {_} r xs ↦ by cases r; exact (hbotQ (xs 0)).elim }⟩,
    FirstOrder.Language.Substructure.fg_bot⟩

/-- Schmerl's cut-extension characterization: a partially ordered set `P` is a countable universal
homogeneous poset if and only if `P` is countable and satisfies `HasFiniteCutExtension P`. -/
theorem isUniversalHomogeneousPoset_iff_hasFiniteCutExtension {P : Type u} [PartialOrder P] :
    IsUniversalHomogeneousPoset P ↔ Countable P ∧ HasFiniteCutExtension P := by
  refine ⟨fun hP ↦ ⟨hP.countable, hP.hasFiniteCutExtension⟩, fun ⟨hC, hcut⟩ ↦ ?_⟩
  let strP : FirstOrder.Language.order.Structure P := FirstOrder.Language.orderStructure P
  have hUltra : FirstOrder.Language.order.IsUltrahomogeneous P :=
    (FirstOrder.Language.isUltrahomogeneous_iff_IsExtensionPair
      FirstOrder.Language.Structure.cg_of_countable).2
      (isExtensionPair_of_hasFiniteCutExtension hcut)
  refine isUniversalHomogeneousPoset_iff_isHomogeneousPoset.mpr
    ⟨hC, fun Q _ _ ↦ ?_, isHomogeneousPoset_iff_isUltrahomogeneous.mpr hUltra⟩
  let strQ : FirstOrder.Language.order.Structure Q := FirstOrder.Language.orderStructure Q
  obtain ⟨e, -⟩ := FirstOrder.Language.embedding_from_cg
    FirstOrder.Language.Structure.cg_of_countable (emptyFGEquiv_order Q P)
    (isExtensionPair_of_hasFiniteCutExtension hcut)
  exact ⟨FirstOrder.Language.order.embeddingEquivOrderEmbedding e⟩

private lemma pair_lower_singleton_of_lt {P : Type*} [PartialOrder P] [DecidableEq P]
    {x y : P} (hxy : x < y) : ∀ a ∈ ({x, y} : Finset P), ∀ b ∈ ({x} : Finset P), a ≤ b →
      a ∈ ({x} : Finset P) := by
  intro a ha b hb hab; rw [Finset.mem_singleton] at hb ⊢; subst hb
  rcases Finset.mem_insert.mp ha with rfl | hay
  · rfl
  · rw [Finset.mem_singleton] at hay; subst hay; exact absurd hab hxy.not_ge

namespace IsUniversalHomogeneousPoset
variable {P : Type u} [PartialOrder P]

/-- For any poset `Q` and countable universal homogeneous poset `P`, `(Q, P)` is an extension pair
in `FirstOrder.Language.order`. -/
theorem isExtensionPair_order (hP : IsUniversalHomogeneousPoset P) (Q : Type v) [PartialOrder Q]
    [FirstOrder.Language.order.Structure Q] [FirstOrder.Language.order.OrderedStructure Q]
    [FirstOrder.Language.order.Structure P] [FirstOrder.Language.order.OrderedStructure P] :
    FirstOrder.Language.order.IsExtensionPair Q P :=
  isExtensionPair_of_hasFiniteCutExtension hP.hasFiniteCutExtension

/-- Countable universality across arbitrary universes: every countable poset `Q` embeds into `P`. -/
theorem nonempty_orderEmbedding_of_countable (hP : IsUniversalHomogeneousPoset P)
    (Q : Type v) [PartialOrder Q] [Countable Q] : Nonempty (Q ↪o P) := by
  let strP : FirstOrder.Language.order.Structure P := FirstOrder.Language.orderStructure P
  let strQ : FirstOrder.Language.order.Structure Q := FirstOrder.Language.orderStructure Q
  obtain ⟨e, -⟩ := FirstOrder.Language.embedding_from_cg
    FirstOrder.Language.Structure.cg_of_countable (emptyFGEquiv_order Q P)
    (hP.isExtensionPair_order Q)
  exact ⟨FirstOrder.Language.order.embeddingEquivOrderEmbedding e⟩

/-- Uniqueness up to order isomorphism across arbitrary universes: any two countable universal
homogeneous posets `P` and `Q` are order-isomorphic. -/
theorem nonempty_orderIso {Q : Type v} [PartialOrder Q]
    (hP : IsUniversalHomogeneousPoset P) (hQ : IsUniversalHomogeneousPoset Q) :
    Nonempty (P ≃o Q) := by
  have : Countable P := hP.countable; have : Countable Q := hQ.countable
  let strP : FirstOrder.Language.order.Structure P := FirstOrder.Language.orderStructure P
  let strQ : FirstOrder.Language.order.Structure Q := FirstOrder.Language.orderStructure Q
  obtain ⟨e, -⟩ := FirstOrder.Language.equiv_between_cg
    FirstOrder.Language.Structure.cg_of_countable FirstOrder.Language.Structure.cg_of_countable
    (emptyFGEquiv_order P Q) (hQ.isExtensionPair_order P) (hP.isExtensionPair_order Q)
  exact ⟨FirstOrder.Language.order.equivEquivOrderIso e⟩

/-- The order dual `Pᵒᵈ` of a countable universal homogeneous poset is universal homogeneous. -/
theorem orderDual (hP : IsUniversalHomogeneousPoset P) : IsUniversalHomogeneousPoset Pᵒᵈ :=
  isUniversalHomogeneousPoset_orderDual_iff.mpr hP

/-- Self-duality: every countable universal homogeneous poset is order-isomorphic to `Pᵒᵈ`. -/
theorem nonempty_orderIso_orderDual (hP : IsUniversalHomogeneousPoset P) : Nonempty (P ≃o Pᵒᵈ) :=
  hP.nonempty_orderIso hP.orderDual

/-- Every countable universal homogeneous poset is nonempty. -/
theorem nonempty (hP : IsUniversalHomogeneousPoset P) : Nonempty P :=
  nonempty_of_hasFiniteCutExtension hP.hasFiniteCutExtension

/-- Every element of a countable universal homogeneous poset has a strictly smaller element. -/
theorem exists_lt (hP : IsUniversalHomogeneousPoset P) (x : P) : ∃ y : P, y < x := by
  classical
  obtain ⟨y, hyF, hy⟩ := hP.hasFiniteCutExtension (F := {x}) (L := ∅) (U := {x})
    (by simp [IsStrictOrderCut])
  have hyx : y ≤ x := (hy x (Finset.mem_singleton_self x)).2.mpr (Finset.mem_singleton_self x)
  exact ⟨y, lt_of_le_of_ne hyx (Finset.notMem_singleton.mp hyF)⟩

/-- Every countable universal homogeneous poset satisfies `NoMinOrder`. -/
theorem noMinOrder (hP : IsUniversalHomogeneousPoset P) : NoMinOrder P := ⟨hP.exists_lt⟩

/-- No element of a countable universal homogeneous poset is minimal. -/
theorem not_minimal_true (hP : IsUniversalHomogeneousPoset P) (x : P) :
    ¬ Minimal (fun _ ↦ True) x := by
  rw [minimal_true]; obtain ⟨y, hy⟩ := hP.exists_lt x; exact fun hmin ↦ hy.not_ge (hmin hy.le)

/-- The set of minimal elements of a countable universal homogeneous poset is empty. -/
theorem minimal_true_eq_empty (hP : IsUniversalHomogeneousPoset P) :
    {x : P | Minimal (fun _ ↦ True) x} = ∅ :=
  Set.eq_empty_of_forall_notMem hP.not_minimal_true

/-- Every element of a countable universal homogeneous poset has a strictly larger element. -/
theorem exists_gt (hP : IsUniversalHomogeneousPoset P) (x : P) : ∃ y : P, x < y :=
  hP.orderDual.exists_lt (OrderDual.toDual x)

/-- Every countable universal homogeneous poset satisfies `NoMaxOrder`. -/
theorem noMaxOrder (hP : IsUniversalHomogeneousPoset P) : NoMaxOrder P := ⟨hP.exists_gt⟩

/-- No element of a countable universal homogeneous poset is maximal. -/
theorem not_maximal_true (hP : IsUniversalHomogeneousPoset P) (x : P) :
    ¬ Maximal (fun _ ↦ True) x := by
  rw [maximal_true]; obtain ⟨y, hy⟩ := hP.exists_gt x; exact fun hmax ↦ hy.not_ge (hmax hy.le)

/-- The set of maximal elements of a countable universal homogeneous poset is empty. -/
theorem maximal_true_eq_empty (hP : IsUniversalHomogeneousPoset P) :
    {x : P | Maximal (fun _ ↦ True) x} = ∅ :=
  Set.eq_empty_of_forall_notMem hP.not_maximal_true

/-- Strict density: between any `x < y` in `P` lies `z` with `x < z ∧ z < y`. -/
theorem exists_between (hP : IsUniversalHomogeneousPoset P) {x y : P} (hxy : x < y) :
    ∃ z : P, x < z ∧ z < y := by
  classical
  have hcut : IsStrictOrderCut ({x, y} : Finset P) {x} {y} := by
    refine ⟨by simp, by simp, pair_lower_singleton_of_lt hxy, ?_, ?_⟩
    · intro a ha b hb hab; rw [Finset.mem_singleton] at ha ⊢; subst ha
      rcases Finset.mem_insert.mp hb with rfl | hby
      · exact absurd hab hxy.not_ge
      · exact Finset.mem_singleton.mp hby
    · intro a ha b hb; rw [Finset.mem_singleton] at ha hb; rwa [ha, hb]
  obtain ⟨z, hzF, hz⟩ := hP.hasFiniteCutExtension hcut
  have hzx : z ≠ x := fun h ↦ hzF (by simp [h])
  have hzy : z ≠ y := fun h ↦ hzF (by simp [h])
  exact ⟨z, lt_of_le_of_ne ((hz x (by simp)).1.mpr (Finset.mem_singleton_self x)) hzx.symm,
    lt_of_le_of_ne ((hz y (by simp)).2.mpr (Finset.mem_singleton_self y)) hzy⟩

/-- Every countable universal homogeneous poset is densely ordered. -/
theorem denselyOrdered (hP : IsUniversalHomogeneousPoset P) : DenselyOrdered P :=
  ⟨fun _ _ ↦ hP.exists_between⟩

/-- Every element of a countable universal homogeneous poset admits an incomparable element. -/
theorem exists_incomparable (hP : IsUniversalHomogeneousPoset P) (x : P) :
    ∃ y : P, ¬ x ≤ y ∧ ¬ y ≤ x := by
  classical
  obtain ⟨y, -, hy⟩ := hP.hasFiniteCutExtension (F := {x}) (L := ∅) (U := ∅)
    (by simp [IsStrictOrderCut])
  obtain ⟨hxy, hyx⟩ := hy x (Finset.mem_singleton_self x)
  exact ⟨y, fun h ↦ Finset.notMem_empty _ (hxy.mp h), fun h ↦ Finset.notMem_empty _ (hyx.mp h)⟩

/-- Every countable universal homogeneous poset is infinite. -/
theorem infinite (hP : IsUniversalHomogeneousPoset P) : Infinite P := by
  obtain ⟨x₀⟩ := hP.nonempty
  let seq : ℕ → P := Nat.rec x₀ fun _ x ↦ (hP.exists_gt x).choose
  exact Infinite.of_injective seq
    (strictMono_nat_of_lt_succ fun n ↦ (hP.exists_gt (seq n)).choose_spec).injective

/-- Every countable universal homogeneous poset is nontrivial. -/
theorem nontrivial (hP : IsUniversalHomogeneousPoset P) : Nontrivial P := by
  have : Infinite P := hP.infinite; infer_instance

end IsUniversalHomogeneousPoset

namespace UniversalHomogeneousPoset
/-- `UniversalHomogeneousPoset` is nonempty. -/
instance instNonempty : Nonempty UniversalHomogeneousPoset :=
  isUniversalHomogeneousPoset_universalHomogeneousPoset.nonempty

/-- `UniversalHomogeneousPoset` has no minimal elements. -/
instance instNoMinOrder : NoMinOrder UniversalHomogeneousPoset :=
  isUniversalHomogeneousPoset_universalHomogeneousPoset.noMinOrder

/-- `UniversalHomogeneousPoset` has no maximal elements. -/
instance instNoMaxOrder : NoMaxOrder UniversalHomogeneousPoset :=
  isUniversalHomogeneousPoset_universalHomogeneousPoset.noMaxOrder

/-- `UniversalHomogeneousPoset` is densely ordered. -/
instance instDenselyOrdered : DenselyOrdered UniversalHomogeneousPoset :=
  isUniversalHomogeneousPoset_universalHomogeneousPoset.denselyOrdered

/-- `UniversalHomogeneousPoset` is infinite. -/
instance instInfinite : Infinite UniversalHomogeneousPoset :=
  isUniversalHomogeneousPoset_universalHomogeneousPoset.infinite

/-- `UniversalHomogeneousPoset` is nontrivial. -/
instance instNontrivial : Nontrivial UniversalHomogeneousPoset :=
  isUniversalHomogeneousPoset_universalHomogeneousPoset.nontrivial
end UniversalHomogeneousPoset

end CutExtensionAndProperties

/-! ### 6. Separation Witnesses for Universality and Homogeneity -/

section SeparationWitnesses

/-- The two-element antichain `Unit ⊕ Unit` admits no order embedding into any linear order `L`. -/
theorem isEmpty_sum_unit_orderEmbedding_of_linearOrder (L : Type*) [LinearOrder L] :
    IsEmpty ((Unit ⊕ Unit) ↪o L) :=
  ⟨fun f ↦ (le_total (f (.inl ())) (f (.inr ()))).elim
    (fun h ↦ Sum.not_inl_le_inr (f.map_rel_iff.mp h))
    (fun h ↦ Sum.not_inr_le_inl (f.map_rel_iff.mp h))⟩

/-- No linearly ordered type satisfies `IsUniversalHomogeneousPoset`. -/
theorem not_isUniversalHomogeneousPoset_of_linearOrder (L : Type*) [LinearOrder L] :
    ¬ IsUniversalHomogeneousPoset L :=
  fun hL ↦ (isEmpty_sum_unit_orderEmbedding_of_linearOrder L).false
    (hL.nonempty_orderEmbedding (Unit ⊕ Unit)).some

/-- The rational line `(ℚ, ≤)` is a homogeneous poset. -/
theorem isHomogeneousPoset_rat : IsHomogeneousPoset ℚ := by
  let strQ : FirstOrder.Language.order.Structure ℚ := FirstOrder.Language.orderStructure ℚ
  exact isHomogeneousPoset_iff_isUltrahomogeneous.mpr
    FirstOrder.Language.isUltrahomogeneous_rat_order

/-- `(ℚ, ≤)` has no minimal elements (`{q : ℚ | Minimal (fun _ ↦ True) q} = ∅`). -/
theorem minimal_true_rat_eq_empty : {q : ℚ | Minimal (fun _ ↦ True) q} = ∅ :=
  Set.eq_empty_of_forall_notMem fun q hq ↦ not_isMin q (minimal_true.mp hq)

/-- `(ℚ, ≤)` has no maximal elements (`{q : ℚ | Maximal (fun _ ↦ True) q} = ∅`). -/
theorem maximal_true_rat_eq_empty : {q : ℚ | Maximal (fun _ ↦ True) q} = ∅ :=
  Set.eq_empty_of_forall_notMem fun q hq ↦ not_isMax q (maximal_true.mp hq)

/-- Separation witness: `(ℚ, ≤)` is countable, homogeneous, densely ordered, and without minimal or
maximal elements, yet is not a countable universal homogeneous poset. -/
theorem not_isUniversalHomogeneousPoset_rat : ¬ IsUniversalHomogeneousPoset ℚ :=
  not_isUniversalHomogeneousPoset_of_linearOrder ℚ

/-- Countable universality of `UniversalHomogeneousPoset ⊕ ℚ`: embeds every countable poset `Q`. -/
theorem nonempty_orderEmbedding_sum_rat_of_countable (Q : Type v) [PartialOrder Q] [Countable Q] :
    Nonempty (Q ↪o UniversalHomogeneousPoset ⊕ ℚ) := by
  obtain ⟨j⟩ :=
    isUniversalHomogeneousPoset_universalHomogeneousPoset.nonempty_orderEmbedding_of_countable Q
  exact ⟨j.trans (OrderEmbedding.ofMapLEIff Sum.inl fun {_ _} ↦ Sum.inl_le_inl_iff)⟩

/-- `UniversalHomogeneousPoset ⊕ ℚ` is densely ordered. -/
theorem denselyOrdered_universalHomogeneousPoset_sum_rat :
    DenselyOrdered (UniversalHomogeneousPoset ⊕ ℚ) := by
  refine ⟨fun x y hxy ↦ ?_⟩
  rcases x with p₁ | q₁ <;> rcases y with p₂ | q₂
  · obtain ⟨p, hp₁, hp₂⟩ := exists_between (Sum.inl_lt_inl_iff.mp hxy)
    exact ⟨.inl p, Sum.inl_lt_inl_iff.mpr hp₁, Sum.inl_lt_inl_iff.mpr hp₂⟩
  · exact (Sum.not_inl_lt_inr hxy).elim
  · exact (Sum.not_inr_lt_inl hxy).elim
  · obtain ⟨q, hq₁, hq₂⟩ := exists_between (Sum.inr_lt_inr_iff.mp hxy)
    exact ⟨.inr q, Sum.inr_lt_inr_iff.mpr hq₁, Sum.inr_lt_inr_iff.mpr hq₂⟩

/-- `UniversalHomogeneousPoset ⊕ ℚ` has no minimal elements. -/
theorem minimal_true_universalHomogeneousPoset_sum_rat_eq_empty :
    {x : UniversalHomogeneousPoset ⊕ ℚ | Minimal (fun _ ↦ True) x} = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x hx ↦ ?_
  have hmin : IsMin x := minimal_true.mp hx
  rcases x with p | q
  · obtain ⟨p', hp'⟩ := isUniversalHomogeneousPoset_universalHomogeneousPoset.exists_lt p
    have hlt : (Sum.inl p' : UniversalHomogeneousPoset ⊕ ℚ) < .inl p := Sum.inl_lt_inl_iff.mpr hp'
    exact hlt.not_ge (hmin hlt.le)
  · have hlt : (Sum.inr (q - 1) : UniversalHomogeneousPoset ⊕ ℚ) < .inr q :=
      Sum.inr_lt_inr_iff.mpr (sub_one_lt q)
    exact hlt.not_ge (hmin hlt.le)

/-- `UniversalHomogeneousPoset ⊕ ℚ` has no maximal elements. -/
theorem maximal_true_universalHomogeneousPoset_sum_rat_eq_empty :
    {x : UniversalHomogeneousPoset ⊕ ℚ | Maximal (fun _ ↦ True) x} = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x hx ↦ ?_
  have hmax : IsMax x := maximal_true.mp hx
  rcases x with p | q
  · obtain ⟨p', hp'⟩ := isUniversalHomogeneousPoset_universalHomogeneousPoset.exists_gt p
    have hlt : (Sum.inl p : UniversalHomogeneousPoset ⊕ ℚ) < .inl p' := Sum.inl_lt_inl_iff.mpr hp'
    exact hlt.not_ge (hmax hlt.le)
  · have hlt : (Sum.inr q : UniversalHomogeneousPoset ⊕ ℚ) < .inr (q + 1) :=
      Sum.inr_lt_inr_iff.mpr (lt_add_one q)
    exact hlt.not_ge (hmax hlt.le)

/-- Dual separation witness: `UniversalHomogeneousPoset ⊕ ℚ` is countable, countably universal,
densely ordered, and without minimal or maximal elements, yet is not homogeneous. -/
theorem not_isHomogeneousPoset_universalHomogeneousPoset_sum_rat :
    ¬ IsHomogeneousPoset (UniversalHomogeneousPoset ⊕ ℚ) := by
  classical
  intro hHom
  have hU := isUniversalHomogeneousPoset_universalHomogeneousPoset
  let p₀ : UniversalHomogeneousPoset := Classical.arbitrary UniversalHomogeneousPoset
  obtain ⟨p₁, hp₀₁⟩ := hU.exists_gt p₀
  have hcut : IsStrictOrderCut ({p₀, p₁} : Finset UniversalHomogeneousPoset) {p₀} ∅ :=
    ⟨by simp, by simp, pair_lower_singleton_of_lt hp₀₁, by simp, by simp⟩
  obtain ⟨p₂, _, hzp⟩ := hU.hasFiniteCutExtension hcut
  have hp₀₂_le : p₀ ≤ p₂ := (hzp p₀ (by simp)).1.mpr (Finset.mem_singleton_self p₀)
  have hp₁₂_not : ¬ p₁ ≤ p₂ := fun h ↦
    hp₀₁.ne (Finset.mem_singleton.mp ((hzp p₁ (by simp)).1.mp h)).symm
  have hp₂₁_not : ¬ p₂ ≤ p₁ := fun h ↦ Finset.notMem_empty _ ((hzp p₁ (by simp)).2.mp h)
  let f : Unit ↪o UniversalHomogeneousPoset ⊕ ℚ :=
    OrderEmbedding.ofMapLEIff (fun _ ↦ .inl p₀) fun {_ _} ↦ iff_of_true le_rfl trivial
  let g : Unit ↪o UniversalHomogeneousPoset ⊕ ℚ :=
    OrderEmbedding.ofMapLEIff (fun _ ↦ .inr 0) fun {_ _} ↦ iff_of_true le_rfl trivial
  obtain ⟨e, he⟩ := hHom Unit f g
  have he₀ : e (.inl p₀) = .inr 0 := he ()
  have hle₁ : (.inr 0 : UniversalHomogeneousPoset ⊕ ℚ) ≤ e (.inl p₁) := by
    rw [← he₀, e.map_rel_iff]; exact Sum.inl_le_inl_iff.mpr hp₀₁.le
  have hle₂ : (.inr 0 : UniversalHomogeneousPoset ⊕ ℚ) ≤ e (.inl p₂) := by
    rw [← he₀, e.map_rel_iff]; exact Sum.inl_le_inl_iff.mpr hp₀₂_le
  rcases hq₁ : e (.inl p₁) with r₁ | q₁
  · rw [hq₁] at hle₁; exact Sum.not_inr_le_inl hle₁
  · rcases hq₂ : e (.inl p₂) with r₂ | q₂
    · rw [hq₂] at hle₂; exact Sum.not_inr_le_inl hle₂
    · rcases le_total q₁ q₂ with hq | hq
      · have hcomp : (Sum.inl p₁ : UniversalHomogeneousPoset ⊕ ℚ) ≤ .inl p₂ := by
          rw [← e.map_rel_iff, hq₁, hq₂]; exact Sum.inr_le_inr_iff.mpr hq
        exact hp₁₂_not (Sum.inl_le_inl_iff.mp hcomp)
      · have hcomp : (Sum.inl p₂ : UniversalHomogeneousPoset ⊕ ℚ) ≤ .inl p₁ := by
          rw [← e.map_rel_iff, hq₁, hq₂]; exact Sum.inr_le_inr_iff.mpr hq
        exact hp₂₁_not (Sum.inl_le_inl_iff.mp hcomp)

/-- `UniversalHomogeneousPoset ⊕ ℚ` is not a countable universal homogeneous poset. -/
theorem not_isUniversalHomogeneousPoset_universalHomogeneousPoset_sum_rat :
    ¬ IsUniversalHomogeneousPoset (UniversalHomogeneousPoset ⊕ ℚ) :=
  fun h ↦ not_isHomogeneousPoset_universalHomogeneousPoset_sum_rat h.isHomogeneousPoset

end SeparationWitnesses
end Order
