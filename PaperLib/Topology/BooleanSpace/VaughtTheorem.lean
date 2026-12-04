module

public import PaperLib.Topology.BooleanSpace.CountableBoolean

import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Vaught's Isomorphism Criterion and Direct-Factor Schröder–Bernstein for PI Algebras

This module establishes clopen transport isomorphisms for topological spaces, Vaught's
back-and-forth isomorphism criterion for countable Boolean algebras, and the Vaught–Hanf
direct-factor Schröder–Bernstein and product-absorption theorems for countable
pseudo-indecomposable Boolean and generalized Boolean algebras.

## Main declarations

- `TopologicalSpace.Clopens.subspaceOrderIso`, `TopologicalSpace.Clopens.sumOrderIso`,
  `TopologicalSpace.Clopens.orderIsoOfHomeomorph`, `TopologicalSpace.Clopens.complSumHomeomorph`:
  clopen principal-interval, disjoint-union, homeomorphism transport, and clopen-partition maps.
- `BooleanAlgebra.IsVaughtRelation`, `BooleanAlgebra.IsVaughtRelation.symm`,
  `BooleanAlgebra.IsVaughtRelation.ofOrderIso`, `BooleanAlgebra.IsVaughtRelation.ofDenselyOrdered`:
  elementwise Vaught relations between Boolean algebras in independent universes.
- `BooleanAlgebra.IsVaughtRelation.exists_orderIso_mem_atom_rel`,
  `BooleanAlgebra.IsVaughtRelation.nonempty_orderIso`,
  `BooleanAlgebra.IsVaughtRelation.exists_orderIso_of_sup_closed`:
  Vaught's Isomorphism Criterion for countable Boolean algebras via finite partitions.
- `BooleanAlgebra.prod_isDirectFactor`,
  `BooleanAlgebra.isDirectFactor_or_of_isPseudoIndecomposable_prod`,
  `BooleanAlgebra.nonempty_orderIso_of_isPseudoIndecomposable_of_isDirectFactor`:
  the Vaught–Hanf Schröder–Bernstein theorem for countable pseudo-indecomposable Boolean algebras.
- `GeneralizedBooleanAlgebra.IsPseudoIndecomposable.top_iic`,
  `GeneralizedBooleanAlgebra.orderIso_prod_of_isPseudoIndecomposable_of_disjoint`,
  `GeneralizedBooleanAlgebra.orderIso_self_prod_of_isPseudoIndecomposable_of_disjoint`,
  `GeneralizedBooleanAlgebra.orderIso_prod_of_isPseudoIndecomposable`:
  direct-product absorption corollaries for pseudo-indecomposable intervals in countable
  generalized Boolean algebras, with positive and negative witnesses under standard Lean axioms.
-/

public section

universe u v

/-! ### Clopen algebra transport -/

namespace TopologicalSpace.Clopens

section Transport

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- For a clopen subset `K` of a topological space `X`, the principal lower interval
`Set.Iic K` in `Clopens X` is order-isomorphic to `Clopens K`. -/
def subspaceOrderIso (K : Clopens X) : Set.Iic K ≃o Clopens K where
  toFun U := ⟨Subtype.val ⁻¹' (U.1 : Set X), U.1.isClopen.preimage continuous_subtype_val⟩
  invFun V := ⟨⟨Subtype.val '' (V : Set K),
    (Topology.IsClosedEmbedding.subtypeVal K.isClosed).isClosedMap _ V.isClosed,
    K.isOpen.isOpenMap_subtype_val _ V.isOpen⟩, Subtype.coe_image_subset (K : Set X) (V : Set K)⟩
  left_inv U := Subtype.ext (Clopens.ext (Set.image_preimage_eq_iff.mpr
    (by rw [Subtype.range_coe]; exact U.2)))
  right_inv V := Clopens.ext (Set.preimage_image_eq _ Subtype.val_injective)
  map_rel_iff' {U₁ U₂} := by
    change Subtype.val ⁻¹' (U₁.1 : Set X) ⊆ Subtype.val ⁻¹' (U₂.1 : Set X) ↔
      (U₁.1 : Set X) ⊆ (U₂.1 : Set X)
    rw [Set.preimage_subset_preimage_iff (by rw [Subtype.range_coe]; exact U₁.2)]

lemma subspaceOrderIso_def (K : Clopens X) :
    (subspaceOrderIso K : Set.Iic K → Clopens K) =
      fun U ↦ ⟨Subtype.val ⁻¹' (U.1 : Set X), U.1.isClopen.preimage continuous_subtype_val⟩ := by
  rfl

@[simp, grind =] lemma coe_subspaceOrderIso_apply (K : Clopens X) (U : Set.Iic K) :
    (subspaceOrderIso K U : Set K) = Subtype.val ⁻¹' (U.1 : Set X) := by rfl

@[simp, grind =] lemma coe_subspaceOrderIso_symm_apply (K : Clopens X) (V : Clopens K) :
    ((subspaceOrderIso K).symm V : Set X) = Subtype.val '' (V : Set K) := by rfl

variable (X Y) in
/-- Clopen subsets of a disjoint union `X ⊕ Y` correspond order-isomorphically to pairs of clopen
subsets `Clopens X × Clopens Y`. -/
def sumOrderIso : Clopens (X ⊕ Y) ≃o Clopens X × Clopens Y where
  toFun K := (⟨Sum.inl ⁻¹' (K : Set (X ⊕ Y)), K.isClopen.preimage continuous_inl⟩,
    ⟨Sum.inr ⁻¹' (K : Set (X ⊕ Y)), K.isClopen.preimage continuous_inr⟩)
  invFun p := ⟨Sum.inl '' (p.1 : Set X) ∪ Sum.inr '' (p.2 : Set Y),
    (Topology.IsClosedEmbedding.inl.isClosedMap _ p.1.isClosed).union
      (Topology.IsClosedEmbedding.inr.isClosedMap _ p.2.isClosed),
    (Topology.IsOpenEmbedding.inl.isOpenMap _ p.1.isOpen).union
      (Topology.IsOpenEmbedding.inr.isOpenMap _ p.2.isOpen)⟩
  left_inv K := Clopens.ext <| by ext z; rcases z with x | y <;> simp
  right_inv p := Prod.ext
    (Clopens.ext <| Set.ext fun x ↦ by
      change x ∈ Sum.inl ⁻¹' (Sum.inl '' (p.1 : Set X) ∪ Sum.inr '' (p.2 : Set Y)) ↔ x ∈ p.1
      simp)
    (Clopens.ext <| Set.ext fun y ↦ by
      change y ∈ Sum.inr ⁻¹' (Sum.inl '' (p.1 : Set X) ∪ Sum.inr '' (p.2 : Set Y)) ↔ y ∈ p.2
      simp)
  map_rel_iff' :=
    ⟨fun h z ↦ Sum.rec (fun _ hx ↦ h.1 hx) (fun _ hy ↦ h.2 hy) z,
     fun h ↦ ⟨fun _ hx ↦ h hx, fun _ hy ↦ h hy⟩⟩

lemma sumOrderIso_def :
    (sumOrderIso X Y : Clopens (X ⊕ Y) → Clopens X × Clopens Y) = fun K ↦
      (⟨Sum.inl ⁻¹' (K : Set (X ⊕ Y)), K.isClopen.preimage continuous_inl⟩,
       ⟨Sum.inr ⁻¹' (K : Set (X ⊕ Y)), K.isClopen.preimage continuous_inr⟩) := by rfl

@[simp, grind =] lemma fst_sumOrderIso_apply (K : Clopens (X ⊕ Y)) :
    ((sumOrderIso X Y K).1 : Set X) = Sum.inl ⁻¹' (K : Set (X ⊕ Y)) := by rfl

@[simp, grind =] lemma snd_sumOrderIso_apply (K : Clopens (X ⊕ Y)) :
    ((sumOrderIso X Y K).2 : Set Y) = Sum.inr ⁻¹' (K : Set (X ⊕ Y)) := by rfl

@[simp, grind =] lemma coe_sumOrderIso_symm_apply (p : Clopens X × Clopens Y) :
    ((sumOrderIso X Y).symm p : Set (X ⊕ Y)) =
      Sum.inl '' (p.1 : Set X) ∪ Sum.inr '' (p.2 : Set Y) := by rfl

/-- A homeomorphism `h : X ≃ₜ Y` induces an order isomorphism `Clopens X ≃o Clopens Y`. -/
def orderIsoOfHomeomorph (h : X ≃ₜ Y) : Clopens X ≃o Clopens Y where
  toFun K := ⟨h.symm ⁻¹' (K : Set X), K.isClopen.preimage h.symm.continuous⟩
  invFun L := ⟨h ⁻¹' (L : Set Y), L.isClopen.preimage h.continuous⟩
  left_inv K := Clopens.ext <| by ext x; simp
  right_inv L := Clopens.ext <| by ext y; simp
  map_rel_iff' {K₁ K₂} := ⟨fun hle x hx ↦ by
    have hx' : h x ∈ h.symm ⁻¹' (K₁ : Set X) := by simp [hx]
    simpa using hle hx', fun hle _ hy ↦ hle hy⟩

lemma orderIsoOfHomeomorph_def (h : X ≃ₜ Y) :
    (orderIsoOfHomeomorph h : Clopens X → Clopens Y) =
      fun K ↦ ⟨h.symm ⁻¹' (K : Set X), K.isClopen.preimage h.symm.continuous⟩ := by rfl

@[simp, grind =] lemma coe_orderIsoOfHomeomorph_apply (h : X ≃ₜ Y) (K : Clopens X) :
    (orderIsoOfHomeomorph h K : Set Y) = h.symm ⁻¹' (K : Set X) := by rfl

@[simp, grind =] lemma coe_orderIsoOfHomeomorph_symm_apply (h : X ≃ₜ Y) (L : Clopens Y) :
    ((orderIsoOfHomeomorph h).symm L : Set X) = h ⁻¹' (L : Set Y) := by rfl

/-- Partitioning a topological space `X` along a clopen subset `U : Clopens X` yields a canonical
homeomorphism `X ≃ₜ U ⊕ (Uᶜ : Clopens X)`. -/
noncomputable def complSumHomeomorph (U : Clopens X) : X ≃ₜ U ⊕ (Uᶜ : Clopens X) where
  toFun x := by classical exact if hx : x ∈ U then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, hx⟩
  invFun := Sum.elim Subtype.val Subtype.val
  left_inv x := by classical by_cases hx : x ∈ U <;> simp [hx]
  right_inv z := by
    classical
    rcases z with ⟨x, hx⟩ | ⟨x, hx⟩
    · simp [hx]
    · have hnot : x ∉ U := hx; simp [hnot]
  continuous_toFun := by
    classical
    refine continuous_def.mpr fun W hW ↦ ?_
    have hpre :
        (fun x : X ↦ if hx : x ∈ U then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, hx⟩) ⁻¹' W =
          (Subtype.val '' (Sum.inl ⁻¹' W : Set U)) ∪
            (Subtype.val '' (Sum.inr ⁻¹' W : Set (Uᶜ : Clopens X))) := by
      ext x; by_cases hx : x ∈ U
      · have hnotc : x ∉ (Uᶜ : Clopens X) := fun hc ↦ hc hx; simp [hx, hnotc]
      · have hc : x ∈ (Uᶜ : Clopens X) := hx; simp [hx, hc]
    rw [hpre]
    exact (U.isOpen.isOpenMap_subtype_val _ (hW.preimage continuous_inl)).union
      ((Uᶜ : Clopens X).isOpen.isOpenMap_subtype_val _ (hW.preimage continuous_inr))
  continuous_invFun := Continuous.sumElim continuous_subtype_val continuous_subtype_val

@[simp, grind =] lemma complSumHomeomorph_symm_inl (U : Clopens X) (x : U) :
    (complSumHomeomorph U).symm (Sum.inl x) = x.1 := by rfl

@[simp, grind =] lemma complSumHomeomorph_symm_inr (U : Clopens X) (x : (Uᶜ : Clopens X)) :
    (complSumHomeomorph U).symm (Sum.inr x) = x.1 := by rfl

end Transport
end TopologicalSpace.Clopens

/-! ### Vaught's Isomorphism Criterion for countable Boolean algebras -/

namespace BooleanAlgebra

/-- A binary relation `rel : A → B → Prop` between Boolean algebras `A` and `B` is an
elementwise Vaught relation if it relates `⊤` to `⊤`, preserves and reflects `⊥`, and satisfies
forth and back relative-complement splitting along principal lower intervals. -/
structure IsVaughtRelation {A : Type u} {B : Type v}
    [BooleanAlgebra A] [BooleanAlgebra B] (rel : A → B → Prop) : Prop where
  /-- The top elements of `A` and `B` are related. -/
  rel_top : rel ⊤ ⊤
  /-- Related elements are simultaneously equal to `⊥`. -/
  eq_bot_iff : ∀ {a : A} {b : B}, rel a b → (a = ⊥ ↔ b = ⊥)
  /-- Forth splitting: every decomposition of `a` into `a₁` and `a \ a₁` lifts to `b`. -/
  forth : ∀ {a : A} {b : B}, rel a b → ∀ a₁ : A, a₁ ≤ a →
    ∃ b₁ : B, b₁ ≤ b ∧ rel a₁ b₁ ∧ rel (a \ a₁) (b \ b₁)
  /-- Back splitting: every decomposition of `b` into `b₁` and `b \ b₁` lifts to `a`. -/
  back : ∀ {a : A} {b : B}, rel a b → ∀ b₁ : B, b₁ ≤ b →
    ∃ a₁ : A, a₁ ≤ a ∧ rel a₁ b₁ ∧ rel (a \ a₁) (b \ b₁)

namespace IsVaughtRelation
section Basic

variable {A : Type u} {B : Type v} [BooleanAlgebra A] [BooleanAlgebra B]

/-- Every Vaught relation relates `⊥` to `⊥`. -/
theorem rel_bot {rel : A → B → Prop} (hR : IsVaughtRelation rel) : rel ⊥ ⊥ := by
  obtain ⟨b₁, _, hrel, _⟩ := hR.forth hR.rel_top ⊥ (bot_le ⊤)
  rwa [(hR.eq_bot_iff hrel).mp rfl] at hrel

/-- Converse of a Vaught relation, swapping `A` and `B`. -/
theorem symm {rel : A → B → Prop} (hR : IsVaughtRelation rel) :
    IsVaughtRelation (fun b a ↦ rel a b) :=
  ⟨hR.rel_top, fun h ↦ (hR.eq_bot_iff h).symm, fun h ↦ hR.back h, fun h ↦ hR.forth h⟩

/-- An order isomorphism `e : A ≃o B` induces a canonical graph Vaught relation `e a = b`. -/
theorem ofOrderIso (e : A ≃o B) : IsVaughtRelation (fun a b ↦ e a = b) where
  rel_top := map_top e
  eq_bot_iff h := by
    subst h
    exact ⟨fun ha ↦ by rw [ha, map_bot], fun hb ↦ e.injective (hb.trans (map_bot e).symm)⟩
  forth h a₁ ha₁ := by
    subst h; exact ⟨e a₁, e.monotone ha₁, rfl, by rw [sdiff_eq, sdiff_eq, map_inf, map_compl]⟩
  back h b₁ hb₁ := by
    subst h; refine ⟨e.symm b₁, e.le_iff_le.mp (by simpa using hb₁), e.apply_symm_apply b₁, ?_⟩
    rw [sdiff_eq, sdiff_eq, map_inf, map_compl, e.apply_symm_apply]

end Basic

section DenselyOrdered

private lemma denselyOrdered_forth {C D : Type*} [BooleanAlgebra C] [BooleanAlgebra D]
    [DenselyOrdered D] {c : C} {d : D} (hcd : c = ⊥ ↔ d = ⊥) (c₁ : C) (hc₁ : c₁ ≤ c) :
    ∃ d₁ : D, d₁ ≤ d ∧ (c₁ = ⊥ ↔ d₁ = ⊥) ∧ (c \ c₁ = ⊥ ↔ d \ d₁ = ⊥) := by
  by_cases hc₁0 : c₁ = ⊥
  · exact ⟨⊥, bot_le d, ⟨fun _ ↦ rfl, fun _ ↦ hc₁0⟩, by simpa [hc₁0] using hcd⟩
  · by_cases hc₁c : c₁ = c
    · subst hc₁c; exact ⟨d, le_rfl, hcd, by simp⟩
    · have hc0 : c ≠ ⊥ := fun h ↦ hc₁0 (le_bot_iff.mp (hc₁.trans h.le))
      obtain ⟨d₁, hd₁0, hd₁d⟩ := exists_between (bot_lt_iff_ne_bot.mpr (hcd.not.mp hc0))
      have hsc : c \ c₁ ≠ ⊥ := fun h ↦ hc₁c (le_antisymm (sdiff_eq_bot_iff.mp h) hc₁).symm
      have hsd : d \ d₁ ≠ ⊥ := fun h ↦ hd₁d.ne (le_antisymm (sdiff_eq_bot_iff.mp h) hd₁d.le).symm
      exact ⟨d₁, hd₁d.le, ⟨fun h ↦ absurd h hc₁0, fun h ↦ absurd h hd₁0.ne'⟩,
        ⟨fun h ↦ absurd h hsc, fun h ↦ absurd h hsd⟩⟩

variable (A : Type u) (B : Type v) [BooleanAlgebra A] [Nontrivial A] [DenselyOrdered A]
  [BooleanAlgebra B] [Nontrivial B] [DenselyOrdered B]

/-- Between any two nontrivial densely ordered (atomless) Boolean algebras, simultaneous
vanishing `a = ⊥ ↔ b = ⊥` forms a Vaught relation. -/
theorem ofDenselyOrdered : IsVaughtRelation (fun (a : A) (b : B) ↦ a = ⊥ ↔ b = ⊥) where
  rel_top := ⟨fun h ↦ absurd h top_ne_bot, fun h ↦ absurd h top_ne_bot⟩
  eq_bot_iff h := h
  forth hab a₁ ha₁ := denselyOrdered_forth hab a₁ ha₁
  back hab b₁ hb₁ := by
    obtain ⟨a₁, ha₁, h₁, h₂⟩ := denselyOrdered_forth hab.symm b₁ hb₁
    exact ⟨a₁, ha₁, h₁.symm, h₂.symm⟩

end DenselyOrdered

section BackAndForth

private lemma sdiff_inf_eq_sdiff {C : Type*} [BooleanAlgebra C] (a x : C) :
    a \ (a ⊓ x) = a \ x := by
  rw [sdiff_eq, compl_inf, inf_sup_left, inf_compl_eq_bot, bot_sup_eq, ← sdiff_eq]

private lemma inf_sup_sdiff_self {C : Type*} [BooleanAlgebra C] (a x : C) :
    a ⊓ x ⊔ a \ x = a := by
  rw [sdiff_eq, ← inf_sup_left, sup_compl_eq_top, inf_top_eq]

private lemma finset_sup_inf_right {ι C : Type*} [BooleanAlgebra C] (I : Finset ι) (f : ι → C)
    (x : C) : I.sup f ⊓ x = I.sup (fun i ↦ f i ⊓ x) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a t _ ih => rw [Finset.sup_insert, Finset.sup_insert, inf_sup_right, ih]

private lemma map_finset_sup_id {C D : Type*} [BooleanAlgebra C] [BooleanAlgebra D]
    (e : C ≃o D) (I : Finset C) : e (I.sup id) = I.sup e := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a t _ ih => rw [Finset.sup_insert, Finset.sup_insert, id_eq, map_sup, ih]

private lemma sup_disjoint_le_iff {k : ℕ} {C : Type*} [BooleanAlgebra C] {u : Fin k → C}
    (hdisj : ∀ ⦃i j : Fin k⦄, i ≠ j → Disjoint (u i) (u j)) (I₁ I₂ : Finset (Fin k)) :
    I₁.sup u ≤ I₂.sup u ↔ ∀ i ∈ I₁, u i ≠ ⊥ → i ∈ I₂ := by
  classical
  refine ⟨fun h i hi₁ hui ↦ ?_, fun h ↦ Finset.sup_le fun i hi₁ ↦ ?_⟩
  · by_contra hi₂
    have hdisj_sup : Disjoint (u i) (I₂.sup u) :=
      Finset.disjoint_sup_right.mpr fun j hj₂ ↦ hdisj (fun hij ↦ hi₂ (hij ▸ hj₂))
    exact hui (disjoint_self.mp (hdisj_sup.mono_right ((Finset.le_sup (f := u) hi₁).trans h)))
  · exact if hui : u i = ⊥ then by simp [hui] else Finset.le_sup (f := u) (h i hi₁ hui)

private lemma disj_sumElim_fin {k : ℕ} {C : Type*} [BooleanAlgebra C] {u l r : Fin k → C}
    (hu : ∀ ⦃i j : Fin k⦄, i ≠ j → Disjoint (u i) (u j))
    (hl : ∀ i, l i ≤ u i) (hr : ∀ i, r i ≤ u i) (hlr : ∀ i, Disjoint (l i) (r i))
    {j₁ j₂ : Fin (k + k)} (hne : j₁ ≠ j₂) :
    Disjoint ((Sum.elim l r ∘ finSumFinEquiv.symm) j₁)
      ((Sum.elim l r ∘ finSumFinEquiv.symm) j₂) := by
  have hne' := finSumFinEquiv.symm.injective.ne hne
  rcases h₁ : finSumFinEquiv.symm j₁ with i₁ | i₁ <;>
    rcases h₂ : finSumFinEquiv.symm j₂ with i₂ | i₂ <;>
    simp only [Function.comp_apply, h₁, h₂, Sum.elim_inl, Sum.elim_inr]
  · exact (hu fun h ↦ hne' (by simp [h₁, h₂, h])).mono (hl i₁) (hl i₂)
  · exact if hij : i₁ = i₂ then hij ▸ hlr i₁ else (hu hij).mono (hl i₁) (hr i₂)
  · exact if hij : i₁ = i₂ then hij ▸ (hlr i₁).symm else (hu hij).mono (hr i₁) (hl i₂)
  · exact (hu fun h ↦ hne' (by simp [h₁, h₂, h])).mono (hr i₁) (hr i₂)

section State

variable {A : Type u} {B : Type v} [BooleanAlgebra A] [BooleanAlgebra B]

private structure BFState (rel : A → B → Prop) where
  (k : ℕ) (u : Fin k → A) (v : Fin k → B)
  rel_uv : ∀ i : Fin k, rel (u i) (v i)
  disj_u : ∀ ⦃i j : Fin k⦄, i ≠ j → Disjoint (u i) (u j)
  disj_v : ∀ ⦃i j : Fin k⦄, i ≠ j → Disjoint (v i) (v j)
  (sup_u : Finset.univ.sup u = ⊤) (sup_v : Finset.univ.sup v = ⊤)

private def BFState.init {rel : A → B → Prop} (hR : IsVaughtRelation rel) : BFState rel :=
  ⟨1, fun _ ↦ ⊤, fun _ ↦ ⊤, fun _ ↦ hR.rel_top,
   fun i j h ↦ absurd (Subsingleton.elim i j) h,
   fun i j h ↦ absurd (Subsingleton.elim i j) h, by simp, by simp⟩

private def BFState.toSymm {rel : A → B → Prop} (s : BFState rel) :
    BFState (fun b a ↦ rel a b) :=
  ⟨s.k, s.v, s.u, s.rel_uv, s.disj_v, s.disj_u, s.sup_v, s.sup_u⟩

private def BFState.ofSymm {rel : A → B → Prop} (s : BFState (fun b a ↦ rel a b)) :
    BFState rel :=
  ⟨s.k, s.v, s.u, s.rel_uv, s.disj_v, s.disj_u, s.sup_v, s.sup_u⟩

private def PairGenerated {rel : A → B → Prop} (s : BFState rel) (a : A) (b : B) : Prop :=
  ∃ I : Finset (Fin s.k), I.sup s.u = a ∧ I.sup s.v = b

private def Refines {rel : A → B → Prop} (s t : BFState rel) : Prop :=
  ∀ i : Fin s.k, PairGenerated t (s.u i) (s.v i)

private lemma refines_refl {rel : A → B → Prop} (s : BFState rel) : Refines s s :=
  fun i ↦ ⟨{i}, by simp, by simp⟩

private lemma pairGenerated_mono {rel : A → B → Prop} {s t : BFState rel} (hst : Refines s t)
    {a : A} {b : B} (hab : PairGenerated s a b) : PairGenerated t a b := by
  classical
  obtain ⟨I, hIu, hIv⟩ := hab
  choose J hJu hJv using hst
  refine ⟨I.biUnion J, ?_, ?_⟩ <;> rw [Finset.sup_biUnion]
  · exact (Finset.sup_congr rfl fun i _ ↦ hJu i).trans hIu
  · exact (Finset.sup_congr rfl fun i _ ↦ hJv i).trans hIv

private lemma refines_trans {rel : A → B → Prop} {s t w : BFState rel}
    (hst : Refines s t) (htw : Refines t w) : Refines s w :=
  fun i ↦ pairGenerated_mono htw (hst i)

private lemma pairGenerated_le_iff {rel : A → B → Prop} (hR : IsVaughtRelation rel)
    {s : BFState rel} {a₁ a₂ : A} {b₁ b₂ : B}
    (h₁ : PairGenerated s a₁ b₁) (h₂ : PairGenerated s a₂ b₂) :
    a₁ ≤ a₂ ↔ b₁ ≤ b₂ := by
  obtain ⟨I₁, rfl, rfl⟩ := h₁; obtain ⟨I₂, rfl, rfl⟩ := h₂
  rw [sup_disjoint_le_iff s.disj_u, sup_disjoint_le_iff s.disj_v]
  exact forall₂_congr fun i _ ↦ imp_congr_left (not_congr (hR.eq_bot_iff (s.rel_uv i)))

private noncomputable def forthStep {rel : A → B → Prop} (hR : IsVaughtRelation rel)
    (s : BFState rel) (x : A) :
    {t : BFState rel // Refines s t ∧ ∃ b : B, PairGenerated t x b} := by
  classical
  have hex : ∀ i : Fin s.k, ∃ w : B,
      w ≤ s.v i ∧ rel (s.u i ⊓ x) w ∧ rel (s.u i \ x) (s.v i \ w) := fun i ↦ by
    obtain ⟨w, hw, h₁, h₂⟩ := hR.forth (s.rel_uv i) (s.u i ⊓ x) inf_le_left
    exact ⟨w, hw, h₁, sdiff_inf_eq_sdiff (s.u i) x ▸ h₂⟩
  choose w hw_le hrel₁ hrel₂ using hex
  let u' : Fin (s.k + s.k) → A :=
    Sum.elim (fun i ↦ s.u i ⊓ x) (fun i ↦ s.u i \ x) ∘ finSumFinEquiv.symm
  let v' : Fin (s.k + s.k) → B :=
    Sum.elim w (fun i ↦ s.v i \ w i) ∘ finSumFinEquiv.symm
  have href_aux : ∀ i : Fin s.k,
      ({finSumFinEquiv (Sum.inl i), finSumFinEquiv (Sum.inr i)} : Finset _).sup u' = s.u i ∧
      ({finSumFinEquiv (Sum.inl i), finSumFinEquiv (Sum.inr i)} : Finset _).sup v' = s.v i :=
    fun i ↦ by
      simp only [Finset.sup_insert, Finset.sup_singleton, u', v', Function.comp_apply,
        Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
      exact ⟨inf_sup_sdiff_self (s.u i) x, sup_sdiff_cancel_right (hw_le i)⟩
  let t : BFState rel :=
    { k := s.k + s.k, u := u', v := v'
      rel_uv := fun j ↦ by
        rcases h : finSumFinEquiv.symm j with i | i <;> simp [u', v', h, hrel₁, hrel₂]
      disj_u := fun _ _ hne ↦ disj_sumElim_fin s.disj_u (fun _ ↦ inf_le_left)
        (fun _ ↦ sdiff_le) (fun _ ↦ disjoint_sdiff_self_right.mono_left inf_le_right) hne
      disj_v := fun _ _ hne ↦ disj_sumElim_fin s.disj_v hw_le
        (fun _ ↦ sdiff_le) (fun _ ↦ disjoint_sdiff_self_right) hne
      sup_u := top_unique <| s.sup_u ▸ Finset.sup_le fun i _ ↦
        (href_aux i).1 ▸ Finset.sup_mono (Finset.subset_univ _)
      sup_v := top_unique <| s.sup_v ▸ Finset.sup_le fun i _ ↦
        (href_aux i).2 ▸ Finset.sup_mono (Finset.subset_univ _) }
  refine ⟨t, fun i ↦ ⟨{finSumFinEquiv (Sum.inl i), finSumFinEquiv (Sum.inr i)}, href_aux i⟩, ?_⟩
  let Ix : Finset (Fin (s.k + s.k)) :=
    Finset.univ.image (fun i : Fin s.k ↦ finSumFinEquiv (Sum.inl i))
  refine ⟨Ix.sup t.v, Ix, ?_, rfl⟩
  have hcomp : (t.u ∘ fun i : Fin s.k ↦ finSumFinEquiv (Sum.inl i)) = fun i ↦ s.u i ⊓ x := by
    ext i; simp [t, u']
  rw [Finset.sup_image, hcomp, ← finset_sup_inf_right, s.sup_u, top_inf_eq]

private noncomputable def backStep {rel : A → B → Prop} (hR : IsVaughtRelation rel)
    (s : BFState rel) (y : B) :
    {t : BFState rel // Refines s t ∧ ∃ a : A, PairGenerated t a y} :=
  let res := forthStep hR.symm s.toSymm y
  ⟨res.1.ofSymm, fun i ↦ let ⟨I, hv, hu⟩ := res.2.1 i; ⟨I, hu, hv⟩,
    let ⟨a, I, hv, hu⟩ := res.2.2; ⟨a, I, hu, hv⟩⟩

end State

section CountableCriterion

variable {A : Type u} {B : Type v} [BooleanAlgebra A] [Countable A]
  [BooleanAlgebra B] [Countable B]

/-- **Vaught's Isomorphism Criterion** (with elementwise disjoint-partition witness):
given a Vaught relation `rel` between countable Boolean algebras `A` and `B`, there exists an order
isomorphism `e : A ≃o B` such that every `a : A` decomposes as a finite supremum of pairwise
disjoint elements `x ∈ s` satisfying `rel x (e x)`. -/
theorem exists_orderIso_mem_atom_rel {rel : A → B → Prop} (hR : IsVaughtRelation rel) :
    ∃ e : A ≃o B, ∀ a : A, ∃ s : Finset A,
      (s : Set A).Pairwise Disjoint ∧ s.sup id = a ∧ ∀ x ∈ s, rel x (e x) := by
  classical
  obtain ⟨fA, hfA⟩ := exists_surjective_nat A
  obtain ⟨fB, hfB⟩ := exists_surjective_nat B
  let seq : ℕ → BFState rel := fun n ↦
    Nat.rec (BFState.init hR) (fun k s ↦ (backStep hR (forthStep hR s (fA k)).1 (fB k)).1) n
  have hstep_ref : ∀ n, Refines (seq n) (seq (n + 1)) := fun n ↦
    refines_trans (forthStep hR (seq n) (fA n)).2.1
      (backStep hR (forthStep hR (seq n) (fA n)).1 (fB n)).2.1
  have hseq_ref : ∀ {m n}, m ≤ n → Refines (seq m) (seq n) := by
    intro m n hmn; induction hmn with
    | refl => exact refines_refl _
    | @step k _ ih => exact refines_trans ih (hstep_ref k)
  let G : A → B → Prop := fun a b ↦ ∃ n : ℕ, PairGenerated (seq n) a b
  have hG_le : ∀ {a₁ a₂ b₁ b₂}, G a₁ b₁ → G a₂ b₂ → (a₁ ≤ a₂ ↔ b₁ ≤ b₂) := by
    rintro a₁ a₂ b₁ b₂ ⟨n₁, h₁⟩ ⟨n₂, h₂⟩
    exact pairGenerated_le_iff hR
      (pairGenerated_mono (hseq_ref (Nat.le_max_left n₁ n₂)) h₁)
      (pairGenerated_mono (hseq_ref (Nat.le_max_right n₁ n₂)) h₂)
  have hG_left : ∀ a : A, ∃ b : B, G a b := fun a ↦ by
    obtain ⟨n, rfl⟩ := hfA a; obtain ⟨b, hb⟩ := (forthStep hR (seq n) (fA n)).2.2
    exact ⟨b, n + 1,
      pairGenerated_mono (backStep hR (forthStep hR (seq n) (fA n)).1 (fB n)).2.1 hb⟩
  have hG_right : ∀ b : B, ∃ a : A, G a b := fun b ↦ by
    obtain ⟨n, rfl⟩ := hfB b
    obtain ⟨a, ha⟩ := (backStep hR (forthStep hR (seq n) (fA n)).1 (fB n)).2.2
    exact ⟨a, n + 1, ha⟩
  let toF : A → B := fun a ↦ Classical.choose (hG_left a)
  have htoF : ∀ a : A, G a (toF a) := fun a ↦ Classical.choose_spec (hG_left a)
  let invF : B → A := fun b ↦ Classical.choose (hG_right b)
  have hinvF : ∀ b : B, G (invF b) b := fun b ↦ Classical.choose_spec (hG_right b)
  let e : A ≃o B :=
    { toFun := toF, invFun := invF
      left_inv := fun a ↦ le_antisymm ((hG_le (hinvF (toF a)) (htoF a)).mpr le_rfl)
        ((hG_le (htoF a) (hinvF (toF a))).mpr le_rfl)
      right_inv := fun b ↦ le_antisymm ((hG_le (htoF (invF b)) (hinvF b)).mp le_rfl)
        ((hG_le (hinvF b) (htoF (invF b))).mp le_rfl)
      map_rel_iff' := fun {a₁ a₂} ↦ (hG_le (htoF a₁) (htoF a₂)).symm }
  refine ⟨e, fun a ↦ ?_⟩
  obtain ⟨n, I, hIu, _⟩ := htoF a
  refine ⟨I.image (seq n).u, ?_, by rw [Finset.sup_image]; exact hIu, ?_⟩
  · intro x hx y hy hne
    rw [Finset.mem_coe, Finset.mem_image] at hx hy
    rcases hx with ⟨i, _, rfl⟩; rcases hy with ⟨j, _, rfl⟩
    exact (seq n).disj_u fun hij ↦ hne (congrArg (seq n).u hij)
  · intro x hx
    rw [Finset.mem_image] at hx; rcases hx with ⟨i, _, rfl⟩
    have hGi : G ((seq n).u i) ((seq n).v i) := ⟨n, {i}, by simp, by simp⟩
    have heq : e ((seq n).u i) = (seq n).v i := le_antisymm
      ((hG_le (htoF ((seq n).u i)) hGi).mp le_rfl) ((hG_le hGi (htoF ((seq n).u i))).mp le_rfl)
    exact heq ▸ (seq n).rel_uv i

/-- **Vaught's Isomorphism Criterion**: the existence of a Vaught relation between countable
Boolean algebras `A` and `B` implies `Nonempty (A ≃o B)`. -/
theorem nonempty_orderIso {rel : A → B → Prop} (hR : IsVaughtRelation rel) : Nonempty (A ≃o B) :=
  let ⟨e, _⟩ := hR.exists_orderIso_mem_atom_rel; ⟨e⟩

/-- If a Vaught relation `rel` between countable Boolean algebras `A` and `B` is closed under
binary suprema of disjoint pairs, there exists an order isomorphism `e : A ≃o B` satisfying
`rel a (e a)` for every `a : A`. -/
theorem exists_orderIso_of_sup_closed {rel : A → B → Prop} (hR : IsVaughtRelation rel)
    (hsup : ∀ {a₁ a₂ : A} {b₁ b₂ : B},
      Disjoint a₁ a₂ → Disjoint b₁ b₂ → rel a₁ b₁ → rel a₂ b₂ →
        rel (a₁ ⊔ a₂) (b₁ ⊔ b₂)) :
    ∃ e : A ≃o B, ∀ a : A, rel a (e a) := by
  classical
  obtain ⟨e, hatom⟩ := hR.exists_orderIso_mem_atom_rel
  refine ⟨e, fun a ↦ ?_⟩
  obtain ⟨s, hdisj, hsup_eq, hrel⟩ := hatom a
  have hfin : ∀ t : Finset A, (t : Set A).Pairwise Disjoint → (∀ x ∈ t, rel x (e x)) →
      rel (t.sup id) (t.sup e) := by
    intro t; induction t using Finset.induction_on with
    | empty => intro _ _; simpa using hR.rel_bot
    | insert x t hxt ih =>
      intro hdt hrt
      rw [Finset.sup_insert, Finset.sup_insert, id_eq]
      have hdx : Disjoint x (t.sup id) := Finset.disjoint_sup_right.mpr fun y hy ↦
        hdt (Finset.mem_insert_self x t) (Finset.mem_insert_of_mem hy) (fun hxy ↦ hxt (hxy ▸ hy))
      have hde : Disjoint (e x) (t.sup e) := by
        rw [← map_finset_sup_id e t, disjoint_iff, ← map_inf, disjoint_iff.mp hdx, map_bot]
      exact hsup hdx hde (hrt x (Finset.mem_insert_self x t))
        (ih (hdt.mono (Finset.subset_insert x t)) fun y hy ↦ hrt y (Finset.mem_insert_of_mem hy))
  have hres := hfin s hdisj hrel
  rwa [← map_finset_sup_id e s, hsup_eq] at hres

end CountableCriterion
end BackAndForth
end IsVaughtRelation

/-! ### Vaught–Hanf Schröder–Bernstein theorem for pseudo-indecomposable Boolean algebras -/

section PseudoIndecomposableSchroderBernstein

private def iicTopOrderIso (C : Type*) [BooleanAlgebra C] : Set.Iic (⊤ : C) ≃o C :=
  ⟨⟨Subtype.val, fun c ↦ ⟨c, le_top c⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩

private def iicCongr {R : Type*} [Preorder R] {a b : R} (h : a = b) : Set.Iic a ≃o Set.Iic b :=
  h ▸ OrderIso.refl (Set.Iic a)

private def prodCongrOrderIso {P₁ P₂ Q₁ Q₂ : Type*} [PartialOrder P₁] [PartialOrder P₂]
    [PartialOrder Q₁] [PartialOrder Q₂] (e₁ : P₁ ≃o Q₁) (e₂ : P₂ ≃o Q₂) :
    P₁ × P₂ ≃o Q₁ × Q₂ :=
  ⟨⟨fun p ↦ (e₁ p.1, e₂ p.2), fun q ↦ (e₁.symm q.1, e₂.symm q.2),
    fun p ↦ Prod.ext (e₁.symm_apply_apply p.1) (e₂.symm_apply_apply p.2),
    fun q ↦ Prod.ext (e₁.apply_symm_apply q.1) (e₂.apply_symm_apply q.2)⟩,
   ⟨fun h ↦ ⟨(e₁.le_iff_le).mp h.1, (e₂.le_iff_le).mp h.2⟩,
    fun h ↦ ⟨e₁.monotone h.1, e₂.monotone h.2⟩⟩⟩

private def iicProdOrderIso {P Q : Type*} [BooleanAlgebra P] [BooleanAlgebra Q] (p : P) (q : Q) :
    Set.Iic (p, q) ≃o Set.Iic p × Set.Iic q :=
  ⟨⟨fun z ↦ (⟨z.1.1, z.2.1⟩, ⟨z.1.2, z.2.2⟩), fun w ↦ ⟨(w.1.1, w.2.1), w.1.2, w.2.2⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩

private def iicProdTopBotOrderIso (P Q : Type*) [BooleanAlgebra P] [BooleanAlgebra Q] :
    Set.Iic ((⊤, ⊥) : P × Q) ≃o P :=
  ⟨⟨fun z ↦ z.1.1, fun p ↦ ⟨(p, ⊥), le_top p, le_rfl⟩,
    fun z ↦ Subtype.ext (Prod.ext rfl (le_bot_iff.mp z.2.2).symm), fun _ ↦ rfl⟩,
   fun {z₁ z₂} ↦ ⟨fun hle ↦ ⟨hle, z₁.2.2.trans (bot_le z₂.1.2)⟩, fun hle ↦ hle.1⟩⟩

private def iicProdBotTopOrderIso (P Q : Type*) [BooleanAlgebra P] [BooleanAlgebra Q] :
    Set.Iic ((⊥, ⊤) : P × Q) ≃o Q :=
  ⟨⟨fun z ↦ z.1.2, fun q ↦ ⟨(⊥, q), le_rfl, le_top q⟩,
    fun z ↦ Subtype.ext (Prod.ext (le_bot_iff.mp z.2.1).symm rfl), fun _ ↦ rfl⟩,
   fun {z₁ z₂} ↦ ⟨fun hle ↦ ⟨z₁.2.1.trans (bot_le z₂.1.1), hle⟩, fun hle ↦ hle.2⟩⟩

/-- Direct factors compose componentwise under binary products of Boolean algebras. -/
theorem prod_isDirectFactor {A₁ A₂ B₁ B₂ : Type*} [BooleanAlgebra A₁] [BooleanAlgebra A₂]
    [BooleanAlgebra B₁] [BooleanAlgebra B₂] (h₁ : IsDirectFactor A₁ B₁)
    (h₂ : IsDirectFactor A₂ B₂) : IsDirectFactor (A₁ × A₂) (B₁ × B₂) := by
  obtain ⟨b₁, ⟨e₁⟩⟩ := h₁; obtain ⟨b₂, ⟨e₂⟩⟩ := h₂
  exact ⟨(b₁, b₂), ⟨(prodCongrOrderIso e₁ e₂).trans (iicProdOrderIso b₁ b₂).symm⟩⟩

/-- If `A` is a Boolean algebra whose top element is pseudo-indecomposable and `A` is a direct
factor of `B₁ × B₂`, then `A` is a direct factor of `B₁` or of `B₂`. -/
theorem isDirectFactor_or_of_isPseudoIndecomposable_prod {A B₁ B₂ : Type*} [BooleanAlgebra A]
    [BooleanAlgebra B₁] [BooleanAlgebra B₂]
    (hA : GeneralizedBooleanAlgebra.IsPseudoIndecomposable (⊤ : A))
    (h : IsDirectFactor A (B₁ × B₂)) : IsDirectFactor A B₁ ∨ IsDirectFactor A B₂ := by
  obtain ⟨⟨b₁, b₂⟩, ⟨f⟩⟩ := h
  let g : A ≃o Set.Iic b₁ × Set.Iic b₂ := f.trans (iicProdOrderIso b₁ b₂)
  let u : A := g.symm (⊤, ⊥); have hu_apply : g u = (⊤, ⊥) := g.apply_symm_apply (⊤, ⊥)
  rcases hA.2 u (le_top u) with ⟨⟨eu⟩⟩ | ⟨⟨euc⟩⟩
  · exact Or.inl ⟨b₁, ⟨(iicTopOrderIso A).symm.trans <| eu.symm.trans <| (g.Iic u).trans <|
      (iicCongr hu_apply).trans <| iicProdTopBotOrderIso (Set.Iic b₁) (Set.Iic b₂)⟩⟩
  · have htop_sdiff : (⊤ : A) \ u = uᶜ := by simp [sdiff_eq]
    have hgu_compl : g uᶜ = (⊥, ⊤) :=
      (map_compl g u).trans (hu_apply ▸ Prod.ext compl_top compl_bot)
    exact Or.inr ⟨b₂, ⟨(iicTopOrderIso A).symm.trans <| euc.symm.trans <|
      (iicCongr htop_sdiff).trans <| (g.Iic uᶜ).trans <|
        (iicCongr hgu_compl).trans <| iicProdBotTopOrderIso (Set.Iic b₁) (Set.Iic b₂)⟩⟩

private lemma exists_disjoint_iic_of_prod_isDirectFactor {P Q D : Type*} [BooleanAlgebra P]
    [BooleanAlgebra Q] [BooleanAlgebra D] {d : D} (h : IsDirectFactor (P × Q) (Set.Iic d)) :
    ∃ u v : D, u ≤ d ∧ v ≤ d ∧ Disjoint u v ∧
      Nonempty (P ≃o Set.Iic u) ∧ Nonempty (Q ≃o Set.Iic v) := by
  obtain ⟨w, ⟨f⟩⟩ := h; let g : P × Q ≃o Set.Iic w.1 := f.trans (Set.Iic.orderIsoIicOfMem w.2)
  let u' : Set.Iic w.1 := g (⊤, ⊥); let v' : Set.Iic w.1 := g (⊥, ⊤)
  have huv : Disjoint u'.1 v'.1 := by
    rw [disjoint_iff]; change (g (⊤, ⊥) ⊓ g (⊥, ⊤)).1 = ⊥
    rw [← map_inf, show ((⊤, ⊥) ⊓ (⊥, ⊤) : P × Q) = ⊥ from
      Prod.ext (inf_bot_eq (⊤ : P)) (bot_inf_eq (⊤ : Q)), map_bot]; rfl
  exact ⟨u'.1, v'.1, u'.2.trans w.2, v'.2.trans w.2, huv,
    ⟨((iicProdTopBotOrderIso P Q).symm.trans (g.Iic (⊤, ⊥))).trans
      (Set.Iic.orderIsoIicOfMem u'.2)⟩,
    ⟨((iicProdBotTopOrderIso P Q).symm.trans (g.Iic (⊥, ⊤))).trans
      (Set.Iic.orderIsoIicOfMem v'.2)⟩⟩

private def piMutualDF (A C : Type*) [BooleanAlgebra A] [BooleanAlgebra C] : Prop :=
  IsDirectFactor A C ∧ IsDirectFactor C A

private def piRel (A : Type*) {C D : Type*} [BooleanAlgebra A] [BooleanAlgebra C]
    [BooleanAlgebra D] (c : C) (d : D) : Prop :=
  Nonempty (Set.Iic c ≃o Set.Iic d) ∨ (piMutualDF A (Set.Iic c) ∧ piMutualDF A (Set.Iic d))

private lemma piRel_symm {A C D : Type*} [BooleanAlgebra A] [BooleanAlgebra C] [BooleanAlgebra D]
    {c : C} {d : D} (h : piRel A c d) : piRel A d c :=
  h.elim (fun ⟨e⟩ ↦ Or.inl ⟨e.symm⟩) fun ⟨hc, hd⟩ ↦ Or.inr ⟨hd, hc⟩

private lemma piRel_forth {A C D : Type*} [BooleanAlgebra A] [BooleanAlgebra C] [BooleanAlgebra D]
    (hA : GeneralizedBooleanAlgebra.IsPseudoIndecomposable (⊤ : A))
    {c : C} {d : D} (hcd : piRel A c d) (c₁ : C) (hc₁ : c₁ ≤ c) :
    ∃ d₁ : D, d₁ ≤ d ∧ piRel A c₁ d₁ ∧ piRel A (c \ c₁) (d \ d₁) := by
  rcases hcd with ⟨⟨e⟩⟩ | ⟨⟨hAc, hcA⟩, ⟨hAd, hdA⟩⟩
  · let c₁' : Set.Iic c := ⟨c₁, hc₁⟩; let d₁' : Set.Iic d := e c₁'
    exact ⟨d₁'.1, d₁'.2,
      Or.inl ⟨((Set.Iic.orderIsoIicOfMem hc₁).symm.trans (e.Iic c₁')).trans
        (Set.Iic.orderIsoIicOfMem d₁'.2)⟩,
      Or.inl ⟨((Set.Iic.orderIsoIicComplOfMem hc₁).symm.trans
        ((e.Iic c₁'ᶜ).trans (iicCongr (map_compl e c₁')))).trans
        (Set.Iic.orderIsoIicComplOfMem d₁'.2)⟩⟩
  · have hc₁A := isDirectFactor_trans (isDirectFactor_iic_of_le hc₁) hcA
    have hc₂A := isDirectFactor_trans (isDirectFactor_iic_of_le (sdiff_le (b := c₁))) hcA
    have heC := (Set.Iic.prodOrderIsoSup disjoint_sdiff_self_right).trans
      (iicCongr (sup_sdiff_cancel_right hc₁))
    have hprod_d := isDirectFactor_trans (isDirectFactor_of_orderIso heC)
      (isDirectFactor_trans hcA hAd)
    have hA_prod := isDirectFactor_trans hAc (isDirectFactor_of_orderIso heC.symm)
    rcases isDirectFactor_or_of_isPseudoIndecomposable_prod hA hA_prod with hAc₁ | hAc₂
    · obtain ⟨u, v, hu, hv, huv, ⟨eAu⟩, ⟨ec₂v⟩⟩ := exists_disjoint_iic_of_prod_isDirectFactor
        (isDirectFactor_trans (prod_isDirectFactor hAc₁ (isDirectFactor_refl _)) hprod_d)
      have hu_sdiff : u ≤ d \ v := sdiff_eq_left.mpr huv ▸ sdiff_le_sdiff_right hu
      have hd_sdiff : d \ (d \ v) = v := by rw [sdiff_sdiff_right_self, inf_eq_right.mpr hv]
      exact ⟨d \ v, sdiff_le, Or.inr ⟨⟨hAc₁, hc₁A⟩,
        isDirectFactor_trans (isDirectFactor_of_orderIso eAu) (isDirectFactor_iic_of_le hu_sdiff),
        isDirectFactor_trans (isDirectFactor_iic_of_le sdiff_le) hdA⟩,
        Or.inl ⟨ec₂v.trans (iicCongr hd_sdiff.symm)⟩⟩
    · obtain ⟨u, v, hu, hv, huv, ⟨ec₁u⟩, ⟨eAv⟩⟩ := exists_disjoint_iic_of_prod_isDirectFactor
        (isDirectFactor_trans (prod_isDirectFactor (isDirectFactor_refl _) hAc₂) hprod_d)
      have hv_sdiff : v ≤ d \ u := sdiff_eq_left.mpr huv.symm ▸ sdiff_le_sdiff_right hv
      exact ⟨u, hu, Or.inl ⟨ec₁u⟩, Or.inr ⟨⟨hAc₂, hc₂A⟩,
        isDirectFactor_trans (isDirectFactor_of_orderIso eAv) (isDirectFactor_iic_of_le hv_sdiff),
        isDirectFactor_trans (isDirectFactor_iic_of_le sdiff_le) hdA⟩⟩

private lemma eq_bot_iff_subsingleton_iic {C : Type*} [BooleanAlgebra C] (x : C) :
    x = ⊥ ↔ Subsingleton (Set.Iic x) :=
  ⟨fun hx ↦ ⟨fun u v ↦ Subtype.ext <|
    (le_bot_iff.mp (u.2.trans hx.le)).trans (le_bot_iff.mp (v.2.trans hx.le)).symm⟩,
   fun _ ↦ congrArg Subtype.val (Subsingleton.elim (⟨x, le_rfl⟩ : Set.Iic x) ⟨⊥, bot_le x⟩)⟩

private lemma ne_bot_of_isDirectFactor_iic {A C : Type*} [BooleanAlgebra A] [BooleanAlgebra C]
    (hA : GeneralizedBooleanAlgebra.IsPseudoIndecomposable (⊤ : A))
    {z : C} (hAz : IsDirectFactor A (Set.Iic z)) : z ≠ ⊥ := fun hz ↦ by
  let instSubZ : Subsingleton (Set.Iic z) := (eq_bot_iff_subsingleton_iic z).mp hz
  let instSubA : Subsingleton A := subsingleton_of_isDirectFactor hAz
  exact hA.ne_bot (Subsingleton.elim ⊤ ⊥)

/-- **Vaught–Hanf Schröder–Bernstein Theorem for Pseudo-Indecomposable Boolean Algebras**:
if `A` and `B` are countable Boolean algebras such that `(⊤ : A)` is pseudo-indecomposable,
`IsDirectFactor A B`, and `IsDirectFactor B A`, then `Nonempty (A ≃o B)`. -/
theorem nonempty_orderIso_of_isPseudoIndecomposable_of_isDirectFactor
    {A : Type u} {B : Type v} [BooleanAlgebra A] [Countable A] [BooleanAlgebra B] [Countable B]
    (hA : GeneralizedBooleanAlgebra.IsPseudoIndecomposable (⊤ : A))
    (hAB : IsDirectFactor A B) (hBA : IsDirectFactor B A) : Nonempty (A ≃o B) := by
  have hR : IsVaughtRelation (piRel A : A → B → Prop) :=
    { rel_top := Or.inr
        ⟨⟨isDirectFactor_of_orderIso (iicTopOrderIso A).symm,
          isDirectFactor_of_orderIso (iicTopOrderIso A)⟩,
         ⟨isDirectFactor_trans hAB (isDirectFactor_of_orderIso (iicTopOrderIso B).symm),
          isDirectFactor_trans (isDirectFactor_of_orderIso (iicTopOrderIso B)) hBA⟩⟩
      eq_bot_iff := fun {x y} hxy ↦ hxy.elim
        (fun ⟨e⟩ ↦ by
          rw [eq_bot_iff_subsingleton_iic, eq_bot_iff_subsingleton_iic]
          exact e.toEquiv.subsingleton_congr)
        fun ⟨⟨hAx, _⟩, ⟨hAy, _⟩⟩ ↦ ⟨fun h ↦ absurd h (ne_bot_of_isDirectFactor_iic hA hAx),
          fun h ↦ absurd h (ne_bot_of_isDirectFactor_iic hA hAy)⟩
      forth := fun hxy x₁ hx₁ ↦ piRel_forth hA hxy x₁ hx₁
      back := fun hxy y₁ hy₁ ↦ by
        obtain ⟨x₁, hx₁, h₁, h₂⟩ := piRel_forth hA (piRel_symm hxy) y₁ hy₁
        exact ⟨x₁, hx₁, piRel_symm h₁, piRel_symm h₂⟩ }
  exact hR.nonempty_orderIso

end PseudoIndecomposableSchroderBernstein
end BooleanAlgebra

/-! ### Direct-product absorption for pseudo-indecomposable intervals -/

namespace GeneralizedBooleanAlgebra

/-- An element `a` of a generalized Boolean algebra is pseudo-indecomposable if `(⊤ : Set.Iic a)`
is pseudo-indecomposable in the Boolean algebra `Set.Iic a`. -/
theorem IsPseudoIndecomposable.top_iic {R : Type*} [GeneralizedBooleanAlgebra R] {a : R}
    (ha : IsPseudoIndecomposable a) : IsPseudoIndecomposable (⊤ : Set.Iic a) :=
  isPseudoIndecomposable_of_orderIso_Iic ha (Set.Iic.orderIsoIicOfMem le_rfl).symm

section Absorption

variable {R : Type*} [GeneralizedBooleanAlgebra R] [Countable R] {a b c : R}

/-- If `a` is a pseudo-indecomposable element of a countable generalized Boolean algebra `R`, and
`b, c ≤ a` are disjoint with `Set.Iic b ≃o Set.Iic a`, then
`Set.Iic a ≃o Set.Iic b × Set.Iic c`. -/
theorem orderIso_prod_of_isPseudoIndecomposable_of_disjoint
    (ha : IsPseudoIndecomposable a) (hba : b ≤ a) (hca : c ≤ a) (hbc : Disjoint b c)
    (hb : Nonempty (Set.Iic b ≃o Set.Iic a)) : Nonempty (Set.Iic a ≃o Set.Iic b × Set.Iic c) := by
  obtain ⟨eb⟩ := hb
  exact BooleanAlgebra.nonempty_orderIso_of_isPseudoIndecomposable_of_isDirectFactor ha.top_iic
    (BooleanAlgebra.isDirectFactor_trans (BooleanAlgebra.isDirectFactor_of_orderIso eb.symm)
      (BooleanAlgebra.isDirectFactor_prod_left (Set.Iic b) (Set.Iic c)))
    (BooleanAlgebra.isDirectFactor_trans
      (BooleanAlgebra.isDirectFactor_of_orderIso (Set.Iic.prodOrderIsoSup hbc))
      (BooleanAlgebra.isDirectFactor_iic_of_le (sup_le hba hca)))

/-- If `a` is a pseudo-indecomposable element of a countable generalized Boolean algebra `R`, and
`b, c ≤ a` are disjoint with `Set.Iic b ≃o Set.Iic a`, then `Set.Iic a` absorbs `Set.Iic c` under
binary direct product: `Set.Iic a ≃o Set.Iic a × Set.Iic c`. -/
theorem orderIso_self_prod_of_isPseudoIndecomposable_of_disjoint
    (ha : IsPseudoIndecomposable a) (hba : b ≤ a) (hca : c ≤ a) (hbc : Disjoint b c)
    (hb : Nonempty (Set.Iic b ≃o Set.Iic a)) : Nonempty (Set.Iic a ≃o Set.Iic a × Set.Iic c) := by
  obtain ⟨e⟩ := orderIso_prod_of_isPseudoIndecomposable_of_disjoint ha hba hca hbc hb
  obtain ⟨eb⟩ := hb; exact ⟨e.trans (BooleanAlgebra.prodCongrOrderIso eb (OrderIso.refl _))⟩

/-- If `a` is a pseudo-indecomposable element of a countable generalized Boolean algebra `R`, and
`b, c ≤ a` are disjoint with `Set.Iic b ≃o Set.Iic a` and `Set.Iic c ≃o Set.Iic a`, then
`Set.Iic a ≃o Set.Iic a × Set.Iic a`. -/
theorem orderIso_prod_of_isPseudoIndecomposable
    (ha : IsPseudoIndecomposable a) (hba : b ≤ a) (hca : c ≤ a) (hbc : Disjoint b c)
    (hb : Nonempty (Set.Iic b ≃o Set.Iic a)) (hc : Nonempty (Set.Iic c ≃o Set.Iic a)) :
    Nonempty (Set.Iic a ≃o Set.Iic a × Set.Iic a) := by
  obtain ⟨e⟩ := orderIso_prod_of_isPseudoIndecomposable_of_disjoint ha hba hca hbc hb
  obtain ⟨eb⟩ := hb; obtain ⟨ec⟩ := hc; exact ⟨e.trans (BooleanAlgebra.prodCongrOrderIso eb ec)⟩

end Absorption
end GeneralizedBooleanAlgebra

/-! ### Positive and negative domain witnesses -/

namespace BooleanAlgebra

private lemma instDenselyOrderedIic {B : Type*} [BooleanAlgebra B] [DenselyOrdered B] (b : B) :
    DenselyOrdered (Set.Iic b) := by
  refine ⟨fun x y hxy ↦ ?_⟩
  have hlt : x.1 < y.1 := lt_of_le_of_ne hxy.le fun h ↦ hxy.ne (Subtype.ext h)
  obtain ⟨z, hxz, hzy⟩ := exists_between hlt
  exact ⟨⟨z, hzy.le.trans y.2⟩,
    lt_of_le_of_ne hxz.le (fun h ↦ hxz.ne (congrArg Subtype.val h)),
    lt_of_le_of_ne hzy.le (fun h ↦ hzy.ne (congrArg Subtype.val h))⟩

private lemma nonempty_iic_orderIso_top_of_denselyOrdered {B : Type*}
    [BooleanAlgebra B] [Countable B] [Nontrivial B] [DenselyOrdered B] {b : B} (hb0 : b ≠ ⊥) :
    Nonempty (Set.Iic b ≃o Set.Iic (⊤ : B)) := by
  let instNb : Nontrivial (Set.Iic b) :=
    ⟨⟨(⟨⊥, bot_le b⟩ : Set.Iic b), ⟨b, le_rfl⟩, fun h ↦ hb0 (congrArg Subtype.val h).symm⟩⟩
  let instNt : Nontrivial (Set.Iic (⊤ : B)) :=
    ⟨⟨(⟨⊥, bot_le ⊤⟩ : Set.Iic (⊤ : B)), ⟨⊤, le_rfl⟩,
      fun h ↦ top_ne_bot (congrArg Subtype.val h).symm⟩⟩
  let instDb := instDenselyOrderedIic b; let instDt := instDenselyOrderedIic (⊤ : B)
  exact (IsVaughtRelation.ofDenselyOrdered (Set.Iic b) (Set.Iic (⊤ : B))).nonempty_orderIso

/-- Every countable nontrivial densely ordered Boolean algebra has a pseudo-indecomposable top
element, proved directly via `IsVaughtRelation.ofDenselyOrdered`. -/
theorem isPseudoIndecomposable_top_of_countable_denselyOrdered (B : Type*)
    [BooleanAlgebra B] [Countable B] [Nontrivial B] [DenselyOrdered B] :
    GeneralizedBooleanAlgebra.IsPseudoIndecomposable (⊤ : B) := by
  refine ⟨top_ne_bot, fun b _ ↦ ?_⟩
  by_cases hb0 : b = ⊥
  · subst hb0; rw [sdiff_bot]; exact Or.inr ⟨OrderIso.refl (Set.Iic (⊤ : B))⟩
  · exact Or.inl (nonempty_iic_orderIso_top_of_denselyOrdered hb0)

private def coordClopen (i : ℕ) (val : Bool) : TopologicalSpace.Clopens (ℕ → Bool) :=
  ⟨{y | y i = val}, (isClopen_discrete {val}).preimage (continuous_apply i)⟩

private lemma mem_finset_inf_clopens {X ι : Type*} [TopologicalSpace X] (I : Finset ι)
    (f : ι → TopologicalSpace.Clopens X) (y : X) : y ∈ I.inf f ↔ ∀ i ∈ I, y ∈ f i := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    rw [Finset.inf_empty]; exact ⟨fun _ _ h ↦ absurd h (Finset.notMem_empty _), fun _ ↦ trivial⟩
  | insert i t _ ih =>
    rw [Finset.inf_insert]
    exact ⟨fun h j hj ↦ (Finset.mem_insert.mp hj).elim (fun hij ↦ hij ▸ h.1) (ih.mp h.2 _),
      fun h ↦ ⟨h i (Finset.mem_insert_self i t),
        ih.mpr fun j hj ↦ h j (Finset.mem_insert_of_mem hj)⟩⟩

private lemma denselyOrdered_clopens_cantor :
    DenselyOrdered (TopologicalSpace.Clopens (ℕ → Bool)) := ⟨fun U V hUV ↦ by
  obtain ⟨x, hxV, hxU⟩ : ∃ x : ℕ → Bool, x ∈ V ∧ x ∉ U := by
    by_contra! hsub; exact hUV.ne (le_antisymm hUV.le hsub)
  obtain ⟨I, W, hW, hWU⟩ := isOpen_pi_iff.mp (V \ U).isOpen x ⟨hxV, hxU⟩
  let n : ℕ := I.sup id + 1
  have hnI : n ∉ I := fun hn ↦ Nat.lt_irrefl _ (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))
  let C := (I.inf fun i ↦ coordClopen i (x i)) ⊓ coordClopen n true
  have hmemC : ∀ y, y ∈ C ↔ (∀ i ∈ I, y i = x i) ∧ y n = true := fun y ↦ by
    change y ∈ I.inf (fun i ↦ coordClopen i (x i)) ∧ y ∈ coordClopen n true ↔ _
    rw [mem_finset_inf_clopens]; rfl
  have hC_sub : (C : Set (ℕ → Bool)) ⊆ (V \ U : Set (ℕ → Bool)) := fun y hy ↦
    hWU fun i hi ↦ ((hmemC y).mp hy).1 i hi ▸ (hW i hi).2
  let y₁ := Function.update x n true; let y₂ := Function.update x n false
  have hy₁C : y₁ ∈ C := (hmemC y₁).mpr
    ⟨fun i hi ↦ Function.update_of_ne (fun h : i = n ↦ hnI (h ▸ hi)) true x,
     Function.update_self n true x⟩
  have hy₂VU : y₂ ∈ (V \ U : TopologicalSpace.Clopens (ℕ → Bool)) := hWU fun i hi ↦ by
    simpa [y₂, Function.update_of_ne (fun h : i = n ↦ hnI (h ▸ hi))] using (hW i hi).2
  refine ⟨U ⊔ C, lt_of_le_of_ne le_sup_left fun h ↦ (hC_sub hy₁C).2 (h ▸ Or.inr hy₁C),
    lt_of_le_of_ne (sup_le hUV.le fun z hz ↦ (hC_sub hz).1) fun h ↦ ?_⟩
  rcases (h ▸ hy₂VU.1 : y₂ ∈ U ⊔ C) with hy₂U | hy₂C
  · exact hy₂VU.2 hy₂U
  · exact absurd (by simpa [y₂] using ((hmemC y₂).mp hy₂C).2 : false = true) (by decide)⟩

private lemma countable_clopens_cantor : Countable (TopologicalSpace.Clopens (ℕ → Bool)) :=
  have _ := TopologicalSpace.CompactOpens.instCountable (ℕ → Bool)
  (TopologicalSpace.CompactOpens.toClopensOrderIso (ℕ → Bool)).symm.injective.countable

private lemma nontrivial_clopens_cantor : Nontrivial (TopologicalSpace.Clopens (ℕ → Bool)) :=
  ⟨⟨⊥, ⊤, fun h ↦ by
    have hmem : (fun _ : ℕ ↦ true) ∈ (⊤ : TopologicalSpace.Clopens (ℕ → Bool)) := trivial
    rw [← h] at hmem; exact hmem⟩⟩

/-- Positive witness on an infinite non-atomic carrier: the clopen algebra of the Cantor space
`ℕ → Bool` has a pseudo-indecomposable top element. -/
theorem isPseudoIndecomposable_top_clopens_cantor :
    GeneralizedBooleanAlgebra.IsPseudoIndecomposable
      (⊤ : TopologicalSpace.Clopens (ℕ → Bool)) := by
  let instC := countable_clopens_cantor; let instN := nontrivial_clopens_cantor
  let instD := denselyOrdered_clopens_cantor
  exact isPseudoIndecomposable_top_of_countable_denselyOrdered _

private lemma not_nonempty_orderIso_bool_boolProd : ¬ Nonempty (Bool ≃o Bool × Bool) :=
  fun ⟨e⟩ ↦ by
    have hc := Fintype.card_congr e.toEquiv
    have h1 : Fintype.card Bool = 2 := by decide
    have h2 : Fintype.card (Bool × Bool) = 4 := by decide
    omega

/-- Negative witness: no Vaught relation exists between `Bool` and `Bool × Bool`. -/
theorem not_isVaughtRelation_bool_boolProd (rel : Bool → Bool × Bool → Prop) :
    ¬ IsVaughtRelation rel :=
  fun hR ↦ not_nonempty_orderIso_bool_boolProd hR.nonempty_orderIso

/-- Negative witness: a one-sided direct-factor embedding `IsDirectFactor Bool (Bool × Bool)`
with pseudo-indecomposable `Bool` does not yield an order isomorphism without the converse
direct-factor embedding. -/
theorem not_nonempty_orderIso_bool_boolProd_of_one_sided_isDirectFactor :
    GeneralizedBooleanAlgebra.IsPseudoIndecomposable (⊤ : Bool) ∧
      IsDirectFactor Bool (Bool × Bool) ∧ ¬ Nonempty (Bool ≃o Bool × Bool) := by
  have hatom : IsAtom (⊤ : Bool) := ⟨by decide, fun b hb ↦ Bool.eq_false_iff.mpr hb.ne⟩
  exact ⟨hatom.isPseudoIndecomposable, isDirectFactor_prod_left Bool Bool,
    not_nonempty_orderIso_bool_boolProd⟩

end BooleanAlgebra

namespace GeneralizedBooleanAlgebra

/-- Positive witness on an infinite non-atomic carrier: splitting `Clopens (ℕ → Bool)` along the
first-coordinate cylinder `{x | x 0 = true}` and its complement yields the square absorption
isomorphism `Set.Iic ⊤ ≃o Set.Iic ⊤ × Set.Iic ⊤`. -/
theorem nonempty_orderIso_self_prod_clopens_cantor :
    Nonempty (Set.Iic (⊤ : TopologicalSpace.Clopens (ℕ → Bool)) ≃o
      Set.Iic (⊤ : TopologicalSpace.Clopens (ℕ → Bool)) ×
        Set.Iic (⊤ : TopologicalSpace.Clopens (ℕ → Bool))) := by
  let B := TopologicalSpace.Clopens (ℕ → Bool)
  let instC := BooleanAlgebra.countable_clopens_cantor
  let instN := BooleanAlgebra.nontrivial_clopens_cantor
  let instD := BooleanAlgebra.denselyOrdered_clopens_cantor
  let b : B := BooleanAlgebra.coordClopen 0 true
  have hb0 : b ≠ ⊥ := fun h ↦ by
    have hmem : (fun _ : ℕ ↦ true) ∈ (b : Set (ℕ → Bool)) := rfl; rw [h] at hmem; exact hmem
  have hc0 : bᶜ ≠ ⊥ := fun h ↦ by
    have hmem : (fun _ : ℕ ↦ false) ∈ ((bᶜ : B) : Set (ℕ → Bool)) := by
      change ¬ ((false : Bool) = true); decide
    rw [h] at hmem; exact hmem
  exact orderIso_prod_of_isPseudoIndecomposable
    BooleanAlgebra.isPseudoIndecomposable_top_clopens_cantor le_top le_top disjoint_compl_right
    (BooleanAlgebra.nonempty_iic_orderIso_top_of_denselyOrdered hb0)
    (BooleanAlgebra.nonempty_iic_orderIso_top_of_denselyOrdered hc0)

end GeneralizedBooleanAlgebra
