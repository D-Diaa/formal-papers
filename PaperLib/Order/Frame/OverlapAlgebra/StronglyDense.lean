module

public import PaperLib.Order.Frame.OverlapAlgebra.Basic

/-!
# Strongly Dense Sublocales, Weak-Regular Cores, and Boolean Obstructions

Completes the base-frame theory of overt locales and overlap algebras over an arbitrary frame `Ω`:
automatic Frobenius reciprocity over `Prop` (constructively) and over Boolean base frames, Sambin's
bijection over `Prop`, sublocale quotient homomorphisms, Johnstone's strong density (`j ∘ η = η`),
overtness transfer, the weak-regular core `PaperLib.Nucleus.weakRegularCore`, double-negation
comparison, characterizations of overlap algebras, and Boolean obstructions for overt and pointed
Boolean locales (including constructive excluded middle over `Prop` and `Fin 3` sharpness
witnesses). All proofs rely only on standard Lean axioms.

## Main declarations

- `PaperLib.Order.isFrobeniusOvertPos_of_gc_ofProp`,
  `PaperLib.Order.isFrobeniusOvertPos_of_forall_sup_compl`,
  `PaperLib.Order.isFrobeniusOvertPos_of_completeBooleanAlgebra`,
  `PaperLib.Order.overlapRelationEquivOverlapAlgebra`, `PaperLib.Order.isOverlapAlgebra_id`,
  `PaperLib.Order.isOverlapAlgebra_id_fin_three_and_not_boolean`.
- `PaperLib.Sublocale.quotientFrameHom`,
  `PaperLib.Sublocale.existsUnique_comp_quotientFrameHom_iff`,
  `PaperLib.Sublocale.inducedFrameHom`, `PaperLib.Nucleus.IsStronglyDense`,
  `PaperLib.Sublocale.IsStronglyDense`, `PaperLib.Nucleus.isStronglyDense_tfae`,
  `PaperLib.Nucleus.smallestStronglyDense`, `PaperLib.Sublocale.smallestStronglyDense`,
  `PaperLib.Nucleus.smallestStronglyDense_piConstFrameHom`,
  `PaperLib.Nucleus.smallestStronglyDense_ofProp_set`,
  `PaperLib.Nucleus.IsStronglyDense.isDense`,
  `PaperLib.Nucleus.isStronglyDense_ofProp_iff_isDense`,
  `PaperLib.Sublocale.IsStronglyDense.galoisConnection_induced`,
  `PaperLib.Sublocale.IsStronglyDense.galoisConnection_of_induced`,
  `PaperLib.Sublocale.IsStronglyDense.isOvertLocaleOver_iff`,
  `PaperLib.Nucleus.isStronglyDense_iff_pos_comp_eq`, `PaperLib.Order.isOvertLocaleOver_tfae`,
  `PaperLib.Sublocale.isLeast_smallestStronglyDense_of_isOvertLocaleOver`,
  `PaperLib.Order.exists_isLeast_isStronglyDense_and_isOvertLocaleOver_iff`.
- `PaperLib.Order.overtClosureOperator`, `PaperLib.Nucleus.weakRegularCore`,
  `PaperLib.Sublocale.weakRegularCore`, `PaperLib.Nucleus.weakRegularCore_eq_smallestStronglyDense`,
  `PaperLib.Nucleus.le_weakRegularCore_iff`, `PaperLib.Nucleus.weakRegularCore_apply_eq_sSup`,
  `PaperLib.Nucleus.weakRegularCore_eq_self_iff`, `PaperLib.Sublocale.mem_weakRegularCore_iff`,
  `PaperLib.Nucleus.weakRegularCore_le_doubleNegation`,
  `PaperLib.Nucleus.weakRegularCore_eq_doubleNegation_of_forall_sup_compl`,
  `PaperLib.Nucleus.weakRegularCore_eq_doubleNegation`,
  `PaperLib.Nucleus.weakRegularCore_ofProp_eq_doubleNegation`,
  `PaperLib.Nucleus.weakRegularCore_id_lt_doubleNegation_fin_three`,
  `PaperLib.Sublocale.isOverlapAlgebra_weakRegularCore`,
  `PaperLib.Order.isOverlapAlgebra_iff_weakRegularCore_eq_bot`,
  `PaperLib.Order.isOverlapAlgebra_iff_sublocale_weakRegularCore_eq_top`.
- `PaperLib.Order.sup_compl_eq_top_of_boolean_of_omegaLinear`,
  `PaperLib.Order.sup_compl_eq_top_of_boolean_of_sSupHom_omegaLinear`,
  `PaperLib.Order.sup_compl_eq_top_of_boolean_of_frobenius_pos_top`,
  `PaperLib.Order.sup_compl_eq_top_of_boolean_of_frameHom_retraction`,
  `PaperLib.Order.sup_compl_eq_top_of_boolean_sSupHom_prop`,
  `PaperLib.Order.sup_compl_eq_top_of_boolean_gc_prop`,
  `PaperLib.Order.sup_compl_eq_top_of_boolean_overt_prop`,
  `PaperLib.Order.sup_compl_eq_top_of_boolean_pt_prop`,
  `PaperLib.Order.obstruction_witness_non_frobenius_fin_three`,
  `PaperLib.Order.obstruction_witness_pos_top_ne_top_fin_three`,
  `PaperLib.Order.obstruction_witness_non_boolean_id_fin_three`.

## References

- P. T. Johnstone, *Sketches of an Elephant: A Topos Theory Compendium*, Oxford University Press,
  2002.
- J. Picado and A. Pultr, *Frames and Locales: Topology without Points*, Birkhäuser, 2012.
- F. Ciraulo and G. Sambin, *The overlap algebra of regular opens*, J. Pure Appl. Algebra 214
  (2010), 1988–1995.
- B. Spitters, *Locatedness and overt sublocales*, Ann. Pure Appl. Logic 162 (2010), 36–54.
- F. Ciraulo, *Overlap Algebras as Almost Discrete Locales*, Log. Methods Comput. Sci. 19(4) (2023).
-/

public section

namespace PaperLib

/-! ### Automatic Frobenius reciprocity, Sambin equivalence, and identity witness -/

namespace Order

/-- Constructively, every positivity left adjoint `pos : L → Prop` to `PaperLib.FrameHom.ofProp L`
satisfies Frobenius reciprocity `pos (ofProp L p ⊓ x) = (p ∧ pos x)`. -/
theorem isFrobeniusOvertPos_of_gc_ofProp {L : Type*} [Order.Frame L] {pos : L → Prop}
    (hgc : GaloisConnection pos (FrameHom.ofProp L)) :
    IsFrobeniusOvertPos (FrameHom.ofProp L) pos := by
  rw [isFrobeniusOvertPos_iff]; refine ⟨hgc, fun p x ↦ propext ?_⟩
  rw [FrameHom.ofProp_apply, iSup_inf_eq]; simp_rw [top_inf_eq]
  rw [hgc.l_iSup, iSup_Prop_eq]; exact exists_prop

/-- If every `p : Ω` satisfies `p ⊔ pᶜ = ⊤`, then any left adjoint `pos : L → Ω` to
`η : FrameHom Ω L` automatically satisfies Frobenius reciprocity. -/
theorem isFrobeniusOvertPos_of_forall_sup_compl {Ω L : Type*} [Order.Frame Ω] [Order.Frame L]
    {η : FrameHom Ω L} {pos : L → Ω} (hBool : ∀ p : Ω, p ⊔ pᶜ = ⊤)
    (hgc : GaloisConnection pos η) : IsFrobeniusOvertPos η pos := by
  rw [isFrobeniusOvertPos_iff]; refine ⟨hgc, fun p x ↦ le_antisymm ?_ ?_⟩
  · exact le_inf ((hgc.monotone_l inf_le_left).trans (hgc.l_u_le p)) (hgc.monotone_l inf_le_right)
  · have htop : η p ⊔ η pᶜ = ⊤ := by rw [← map_sup η, hBool p, map_top η]
    have hx : x = η p ⊓ x ⊔ η pᶜ ⊓ x := by
      rw [← inf_sup_right, htop, top_inf_eq]
    have hdisj : p ⊓ pos (η pᶜ ⊓ x) = ⊥ :=
      le_bot_iff.mp ((inf_le_inf_left p ((hgc _ _).mpr inf_le_left)).trans_eq inf_compl_eq_bot)
    calc p ⊓ pos x
      _ = p ⊓ (pos (η p ⊓ x) ⊔ pos (η pᶜ ⊓ x)) := by conv_lhs => rw [hx, hgc.l_sup]
      _ = p ⊓ pos (η p ⊓ x) ⊔ p ⊓ pos (η pᶜ ⊓ x) := inf_sup_left p _ _
      _ = p ⊓ pos (η p ⊓ x) := by rw [hdisj, sup_bot_eq]
      _ ≤ pos (η p ⊓ x) := inf_le_right

/-- Over a complete Boolean algebra `Ω`, every left adjoint `pos : L → Ω` to `η : FrameHom Ω L`
satisfies `PaperLib.Order.IsFrobeniusOvertPos η pos`. -/
theorem isFrobeniusOvertPos_of_completeBooleanAlgebra {Ω L : Type*} [CompleteBooleanAlgebra Ω]
    [Order.Frame L] {η : FrameHom Ω L} {pos : L → Ω} (hgc : GaloisConnection pos η) :
    IsFrobeniusOvertPos η pos :=
  isFrobeniusOvertPos_of_forall_sup_compl (fun _ ↦ sup_compl_eq_top) hgc

/-- Every overlap algebra overt over a complete Boolean algebra `Ω` satisfies `xᶜᶜ = x`. -/
theorem isRegular_of_isOverlapAlgebra_completeBooleanAlgebra {Ω L : Type*}
    [CompleteBooleanAlgebra Ω] [Order.Frame L] {η : FrameHom Ω L} {pos : L → Ω}
    (hgc : GaloisConnection pos η) (hOA : IsOverlapAlgebra pos) (x : L) : xᶜᶜ = x :=
  isRegular_of_isOverlapAlgebra_of_frobenius
    (isFrobeniusOvertPos_of_completeBooleanAlgebra hgc) hOA x

/-- Every overlap algebra overt over a complete Boolean algebra `Ω` satisfies `x ⊔ xᶜ = ⊤`. -/
theorem sup_compl_eq_top_of_isOverlapAlgebra_completeBooleanAlgebra {Ω L : Type*}
    [CompleteBooleanAlgebra Ω] [Order.Frame L] {η : FrameHom Ω L} {pos : L → Ω}
    (hgc : GaloisConnection pos η) (hOA : IsOverlapAlgebra pos) (x : L) : x ⊔ xᶜ = ⊤ :=
  sup_compl_eq_top_of_isOverlapAlgebra_of_frobenius
    (isFrobeniusOvertPos_of_completeBooleanAlgebra hgc) hOA x

/-- Explicit bijection between Sambin overlap relations `rel : L → L → Prop` on a frame `L` and
overlap algebra positivity predicates `pos : L → Prop` left adjoint to
`PaperLib.FrameHom.ofProp L`. -/
def overlapRelationEquivOverlapAlgebra {L : Type*} [Order.Frame L] :
    { rel : L → L → Prop // IsOverlapRelation rel } ≃
      { pos : L → Prop // GaloisConnection pos (FrameHom.ofProp L) ∧ IsOverlapAlgebra pos } where
  toFun r := ⟨fun x ↦ r.1 x x, r.2.galoisConnection_self, r.2.isOverlapAlgebra_self⟩
  invFun p := ⟨fun x y ↦ p.1 (x ⊓ y), p.2.2.isOverlapRelation_inf p.2.1⟩
  left_inv r := by ext x y; exact (r.2.rel_iff_self_inf x y).symm
  right_inv p := by ext x; dsimp only; rw [inf_idem]

lemma overlapRelationEquivOverlapAlgebra_def {L : Type*} [Order.Frame L] :
    ⇑(overlapRelationEquivOverlapAlgebra (L := L)) =
      fun r ↦ ⟨fun x ↦ r.1 x x, r.2.galoisConnection_self, r.2.isOverlapAlgebra_self⟩ := by rfl

@[simp, grind =] lemma overlapRelationEquivOverlapAlgebra_apply {L : Type*} [Order.Frame L]
    (r : { rel : L → L → Prop // IsOverlapRelation rel }) (x : L) :
    (overlapRelationEquivOverlapAlgebra r).1 x = r.1 x x := by rfl

@[simp, grind =] lemma overlapRelationEquivOverlapAlgebra_symm_apply {L : Type*} [Order.Frame L]
    (p : { pos : L → Prop // GaloisConnection pos (FrameHom.ofProp L) ∧ IsOverlapAlgebra pos })
    (x y : L) : (overlapRelationEquivOverlapAlgebra.symm p).1 x y = p.1 (x ⊓ y) := by rfl

/-- Every complete lattice `L` is an overlap algebra over itself via `(id : L → L)`. -/
theorem isOverlapAlgebra_id {L : Type*} [CompleteLattice L] : IsOverlapAlgebra (id : L → L) := by
  rw [isOverlapAlgebra_iff]; intro x y h; simpa only [id_eq, top_inf_eq] using h ⊤

/-- Every frame `L` is Frobenius-overt over itself along `FrameHom.id L` with `pos = id`. -/
theorem isFrobeniusOvertPos_id {L : Type*} [Order.Frame L] :
    IsFrobeniusOvertPos (FrameHom.id L) (id : L → L) :=
  isFrobeniusOvertPos_iff.mpr ⟨GaloisConnection.id, fun _ _ ↦ rfl⟩

/-- On `Fin 3`, the Boolean law `x ⊔ xᶜ = ⊤` fails (specifically at `1`). -/
theorem not_forall_sup_compl_eq_top_fin_three : ¬ ∀ x : Fin 3, x ⊔ xᶜ = ⊤ := fun h ↦ by
  have h1 : (1 : Fin 3)ᶜ = ⊥ := (min_eq_bot.mp inf_compl_eq_bot).resolve_left (by decide)
  have htop := h 1; rw [h1, sup_bot_eq] at htop; exact absurd htop (by decide)

/-- Relative to `Ω = Fin 3` along `FrameHom.id (Fin 3)`, `Fin 3` with `id` is a Frobenius-overt
overlap algebra whose underlying frame is not Boolean. -/
theorem isOverlapAlgebra_id_fin_three_and_not_boolean :
    IsFrobeniusOvertPos (FrameHom.id (Fin 3)) (id : Fin 3 → Fin 3) ∧
      IsOverlapAlgebra (id : Fin 3 → Fin 3) ∧ ¬ ∀ x : Fin 3, x ⊔ xᶜ = ⊤ :=
  ⟨isFrobeniusOvertPos_id, isOverlapAlgebra_id, not_forall_sup_compl_eq_top_fin_three⟩

end Order

/-! ### Sublocale quotient homomorphisms, strong density, and overtness transfer -/

namespace Sublocale

section QuotientAndInduced

variable {L M Ω : Type*} [Order.Frame L] [Order.Frame M] [Order.Frame Ω]

/-- The canonical surjective quotient frame homomorphism `L → S` onto a sublocale `S : Sublocale L`,
sending `x ↦ ⟨S.toNucleus x, _⟩`. -/
def quotientFrameHom (S : Sublocale L) : FrameHom L S where
  toFun x := ⟨S.toNucleus x, SetLike.mem_coe.mp (S.range_toNucleus ▸ Set.mem_range_self x)⟩
  map_inf' x y := Subtype.ext S.toNucleus.map_inf
  map_top' := Subtype.ext (map_top S.toNucleus)
  map_sSup' A := by
    let f : L → S :=
      fun x ↦ ⟨S.toNucleus x, SetLike.mem_coe.mp (S.range_toNucleus ▸ Set.mem_range_self x)⟩
    have hf : f = S.restrict := funext fun x ↦ Subtype.ext (S.toNucleus_apply x)
    change f (sSup A) = sSup (f '' A); rw [hf]; exact map_sSup S.restrict A

lemma quotientFrameHom_def (S : Sublocale L) :
    ⇑(quotientFrameHom S) = fun x ↦
      ⟨S.toNucleus x, SetLike.mem_coe.mp (S.range_toNucleus ▸ Set.mem_range_self x)⟩ := by rfl

@[simp, norm_cast, grind =] theorem coe_quotientFrameHom_apply (S : Sublocale L) (x : L) :
    (quotientFrameHom S x : L) = S.toNucleus x := by rfl

/-- `PaperLib.Sublocale.quotientFrameHom` agrees with `Sublocale.restrict`. -/
theorem quotientFrameHom_eq_restrict (S : Sublocale L) : quotientFrameHom S = S.restrict := by
  ext x; exact S.toNucleus_apply x

@[simp, grind =] theorem quotientFrameHom_of_mem {S : Sublocale L} {x : L} (hx : x ∈ S) :
    quotientFrameHom S x = ⟨x, hx⟩ :=
  Subtype.ext (S.toNucleus.mem_range.mp (S.range_toNucleus.symm ▸ SetLike.mem_coe.mpr hx))

/-- The quotient frame homomorphism `quotientFrameHom S : FrameHom L S` is surjective. -/
theorem quotientFrameHom_surjective (S : Sublocale L) :
    Function.Surjective (quotientFrameHom S) :=
  fun s ↦ ⟨s.1, quotientFrameHom_of_mem s.2⟩

/-- Coequalizer universal property of `PaperLib.Sublocale.quotientFrameHom`: `f : FrameHom L M`
factors uniquely through `quotientFrameHom S` if and only if
`S.toNucleus x₁ = S.toNucleus x₂ → f x₁ = f x₂` for all `x₁, x₂ : L`. -/
theorem existsUnique_comp_quotientFrameHom_iff (S : Sublocale L) (f : FrameHom L M) :
    (∃! g : FrameHom S M, g.comp (quotientFrameHom S) = f) ↔
      ∀ x₁ x₂ : L, S.toNucleus x₁ = S.toNucleus x₂ → f x₁ = f x₂ where
  mp := fun ⟨g, hg, _⟩ x₁ x₂ h ↦ by
    rw [← hg]
    exact congrArg g (Subtype.ext h : quotientFrameHom S x₁ = quotientFrameHom S x₂)
  mpr hf := by
    let g : FrameHom S M :=
      { toFun := fun s ↦ f s.1, map_inf' := fun s₁ s₂ ↦ map_inf f s₁.1 s₂.1, map_top' := map_top f
        map_sSup' := fun A ↦ by
          have hA : A = quotientFrameHom S '' (Subtype.val '' A) := Set.ext fun s ↦
            ⟨fun hs ↦ ⟨s.1, ⟨s, hs, rfl⟩, quotientFrameHom_of_mem s.2⟩,
              by rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; rwa [quotientFrameHom_of_mem t.2]⟩
          have hsup : (sSup A : S) = quotientFrameHom S (sSup (Subtype.val '' A)) := by
            conv_lhs => rw [hA]; exact (map_sSup (quotientFrameHom S) (Subtype.val '' A)).symm
          have hker : S.toNucleus (sSup A).1 = S.toNucleus (sSup (Subtype.val '' A)) := by
            rw [hsup, coe_quotientFrameHom_apply, S.toNucleus.idempotent]
          rw [hf _ _ hker, map_sSup, Set.image_image] }
    refine ⟨g, DFunLike.ext _ _ fun x ↦ hf _ _ (S.toNucleus.idempotent x), fun g' hg' ↦ ?_⟩
    ext s; obtain ⟨x, rfl⟩ := quotientFrameHom_surjective S s
    exact (DFunLike.congr_fun hg' x).trans (hf _ _ (S.toNucleus.idempotent x)).symm

/-- The induced `Ω`-locale frame homomorphism `Ω → S` on a sublocale `S : Sublocale L`, defined as
`(quotientFrameHom S).comp η`. -/
def inducedFrameHom (S : Sublocale L) (η : FrameHom Ω L) : FrameHom Ω S :=
  (quotientFrameHom S).comp η

lemma inducedFrameHom_def (S : Sublocale L) (η : FrameHom Ω L) :
    inducedFrameHom S η = (quotientFrameHom S).comp η := by rfl

@[simp, norm_cast, grind =] theorem coe_inducedFrameHom_apply
    (S : Sublocale L) (η : FrameHom Ω L) (p : Ω) :
    (inducedFrameHom S η p : L) = S.toNucleus (η p) := by rfl

private lemma toNucleus_top : (⊤ : Sublocale L).toNucleus = ⊥ :=
  OrderDual.toDual.injective nucleusIsoSublocale.symm.map_top

end QuotientAndInduced

end Sublocale

namespace Nucleus

section StrongDensity

variable {Ω L : Type*} [Order.Frame Ω] [Order.Frame L]

/-- A nucleus `j : Nucleus L` is *strongly dense* relative to `η : FrameHom Ω L` if
`∀ p : Ω, j (η p) = η p`. -/
def IsStronglyDense (η : FrameHom Ω L) (j : Nucleus L) : Prop := ∀ p : Ω, j (η p) = η p

lemma isStronglyDense_def (η : FrameHom Ω L) (j : Nucleus L) :
    IsStronglyDense η j = ∀ p : Ω, j (η p) = η p := by rfl

lemma isStronglyDense_iff {η : FrameHom Ω L} {j : Nucleus L} :
    IsStronglyDense η j ↔ ∀ p : Ω, j (η p) = η p := Iff.rfl

/-- Composition characterization `(j : L → L) ∘ η = η` of `PaperLib.Nucleus.IsStronglyDense`. -/
theorem isStronglyDense_iff_comp_eq {η : FrameHom Ω L} {j : Nucleus L} :
    IsStronglyDense η j ↔ (j : L → L) ∘ η = η := funext_iff.symm

/-- Range inclusion characterization `Set.range η ⊆ Set.range j` of
`PaperLib.Nucleus.IsStronglyDense`. -/
theorem isStronglyDense_iff_range_subset {η : FrameHom Ω L} {j : Nucleus L} :
    IsStronglyDense η j ↔ Set.range η ⊆ Set.range j :=
  (forall_congr' fun _ ↦ j.mem_range.symm).trans Set.range_subset_iff.symm

/-- The identity nucleus `⊥ : Nucleus L` is strongly dense relative to every `η : FrameHom Ω L`. -/
theorem isStronglyDense_bot (η : FrameHom Ω L) : IsStronglyDense η (⊥ : Nucleus L) := fun _ ↦ rfl

/-- Pointwise inequality characterization `∀ p, j (η p) ≤ η p` of
`PaperLib.Nucleus.IsStronglyDense`. -/
theorem isStronglyDense_iff_forall_apply_le {η : FrameHom Ω L} {j : Nucleus L} :
    IsStronglyDense η j ↔ ∀ p : Ω, j (η p) ≤ η p :=
  forall_congr' fun _ ↦ ⟨le_of_eq, fun h ↦ le_antisymm h j.le_apply⟩

/-- Order-reflection characterization `∀ x p, j x ≤ j (η p) → x ≤ η p` of
`PaperLib.Nucleus.IsStronglyDense`. -/
theorem isStronglyDense_iff_forall_le_of_map_le {η : FrameHom Ω L} {j : Nucleus L} :
    IsStronglyDense η j ↔ ∀ (x : L) (p : Ω), j x ≤ j (η p) → x ≤ η p where
  mp hj _ p hle := j.le_apply.trans (hle.trans_eq (hj p))
  mpr h := isStronglyDense_iff_forall_apply_le.mpr fun p ↦ h (j (η p)) p (j.idempotent (η p)).le

/-- Equivalence between `∀ x p, j x ≤ j (η p) → x ≤ η p` and `∀ p, j (η p) ≤ η p`. -/
theorem forall_le_of_map_le_iff_forall_apply_le {η : FrameHom Ω L} {j : Nucleus L} :
    (∀ (x : L) (p : Ω), j x ≤ j (η p) → x ≤ η p) ↔ ∀ p : Ω, j (η p) ≤ η p :=
  isStronglyDense_iff_forall_le_of_map_le.symm.trans isStronglyDense_iff_forall_apply_le

/-- Three-way equivalence characterizing strong density of `j : Nucleus L` relative to `η`. -/
theorem isStronglyDense_tfae (η : FrameHom Ω L) (j : Nucleus L) :
    List.TFAE [∀ (x : L) (p : Ω), j x ≤ j (η p) → x ≤ η p,
      ∀ p : Ω, j (η p) ≤ η p, IsStronglyDense η j] := by
  rw [List.tfae_cons_cons, List.tfae_cons_cons]
  exact ⟨forall_le_of_map_le_iff_forall_apply_le, isStronglyDense_iff_forall_apply_le.symm,
    List.tfae_singleton _⟩

/-- For a strongly dense nucleus `j`, `j x ≤ j (η p)` holds if and only if `x ≤ η p`. -/
theorem IsStronglyDense.apply_le_apply_iff {η : FrameHom Ω L} {j : Nucleus L}
    (hj : IsStronglyDense η j) (x : L) (p : Ω) : j x ≤ j (η p) ↔ x ≤ η p :=
  ⟨isStronglyDense_iff_forall_le_of_map_le.mp hj x p, fun h ↦ j.monotone h⟩

/-- Constructively, every strongly dense nucleus `j` relative to `η : FrameHom Ω L` is dense. -/
theorem IsStronglyDense.isDense {η : FrameHom Ω L} {j : Nucleus L}
    (hj : IsStronglyDense η j) : j.IsDense := by
  rw [_root_.Nucleus.isDense_iff, ← map_bot η, hj ⊥, map_bot η]

/-- In classical logic, `PaperLib.Nucleus.IsStronglyDense (PaperLib.FrameHom.ofProp L) j` holds if
and only if `j.IsDense`. -/
theorem isStronglyDense_ofProp_iff_isDense {j : Nucleus L} :
    IsStronglyDense (FrameHom.ofProp L) j ↔ j.IsDense where
  mp := IsStronglyDense.isDense
  mpr hj p := by
    by_cases hp : p
    · have htop : FrameHom.ofProp L p = ⊤ :=
        le_antisymm le_top (by rw [FrameHom.ofProp_apply]; exact le_iSup (fun _ : p ↦ (⊤ : L)) hp)
      rw [htop, map_top]
    · have hbot : FrameHom.ofProp L p = ⊥ :=
        le_antisymm (by rw [FrameHom.ofProp_apply]; exact iSup_le fun h ↦ absurd h hp) bot_le
      rw [hbot, _root_.Nucleus.isDense_iff.mp hj]

/-- The smallest strongly dense nucleus on `(L, η)`, defined as
`PaperLib.Nucleus.generated (Set.range η)`. -/
def smallestStronglyDense (η : FrameHom Ω L) : Nucleus L := generated (Set.range η)

lemma smallestStronglyDense_def (η : FrameHom Ω L) :
    smallestStronglyDense η = generated (Set.range η) := by rfl

@[simp, grind =] theorem smallestStronglyDense_apply (η : FrameHom Ω L) (y : L) :
    smallestStronglyDense η y = ⨅ p : Ω, (y ⇨ η p) ⇨ η p := by
  rw [smallestStronglyDense_def, generated_apply, iInf_range]

/-- A nucleus `j` satisfies `j ≤ smallestStronglyDense η` if and only if
`PaperLib.Nucleus.IsStronglyDense η j`. -/
theorem le_smallestStronglyDense_iff {η : FrameHom Ω L} {j : Nucleus L} :
    j ≤ smallestStronglyDense η ↔ IsStronglyDense η j := by
  rw [smallestStronglyDense_def, le_generated_iff, isStronglyDense_iff_range_subset]

/-- `PaperLib.Nucleus.smallestStronglyDense η` is strongly dense relative to `η`. -/
theorem isStronglyDense_smallestStronglyDense (η : FrameHom Ω L) :
    IsStronglyDense η (smallestStronglyDense η) := le_smallestStronglyDense_iff.mp le_rfl

/-- In classical logic, `smallestStronglyDense (PaperLib.FrameHom.ofProp L)` equals
`Nucleus.doubleNegation`. -/
theorem smallestStronglyDense_ofProp_eq_doubleNegation :
    smallestStronglyDense (FrameHom.ofProp L) = _root_.Nucleus.doubleNegation :=
  le_antisymm
    (_root_.Nucleus.isDense_iff_le_doubleNegation.mp
      (isStronglyDense_smallestStronglyDense (FrameHom.ofProp L)).isDense)
    (le_smallestStronglyDense_iff.mpr
      (isStronglyDense_ofProp_iff_isDense.mpr _root_.Nucleus.isDense_doubleNegation))

/-- When `pos ⊣ η`, a nucleus `j` is strongly dense relative to `η` iff `pos ∘ j = pos`. -/
theorem isStronglyDense_iff_pos_comp_eq {η : FrameHom Ω L} {pos : L → Ω}
    (hgc : GaloisConnection pos η) {j : Nucleus L} :
    IsStronglyDense η j ↔ pos ∘ j = pos where
  mp hj := funext fun x ↦ le_antisymm
    ((hgc _ _).mpr ((j.monotone (hgc.le_u_l x)).trans_eq (hj (pos x)))) (hgc.monotone_l j.le_apply)
  mpr h := isStronglyDense_iff_forall_apply_le.mpr fun p ↦ by
    rw [← hgc, ← Function.comp_apply (f := pos) (g := j), h]; exact hgc.l_u_le p

end StrongDensity

/-- Constructively, on any discrete `Ω`-locale `α → Ω`,
`smallestStronglyDense (PaperLib.Order.piConstFrameHom Ω α)` equals `⊥`. -/
theorem smallestStronglyDense_piConstFrameHom (Ω α : Type*) [Order.Frame Ω] :
    smallestStronglyDense (Order.piConstFrameHom Ω α) = ⊥ := by
  refine le_antisymm (fun f ↦ ?_) bot_le; rw [_root_.Nucleus.bot_apply]; intro a
  have hle : smallestStronglyDense (Order.piConstFrameHom Ω α) f ≤
      (f ⇨ Order.piConstFrameHom Ω α (f a)) ⇨ Order.piConstFrameHom Ω α (f a) := by
    rw [smallestStronglyDense_apply]; exact iInf_le _ (f a)
  simpa only [Pi.himp_apply, Order.piConstFrameHom_apply, himp_self, top_himp] using hle a

/-- Constructively, on `Set α`, `smallestStronglyDense (PaperLib.FrameHom.ofProp (Set α))` equals
`⊥`. -/
theorem smallestStronglyDense_ofProp_set (α : Type*) :
    smallestStronglyDense (FrameHom.ofProp (Set α)) = ⊥ := by
  refine le_antisymm (fun s ↦ ?_) bot_le; rw [_root_.Nucleus.bot_apply]; intro a ha
  have h1 : ({a} : Set α) ≤
      (s ⇨ FrameHom.ofProp (Set α) (a ∈ s)) ⇨ FrameHom.ofProp (Set α) (a ∈ s) := by
    refine (Set.singleton_subset_iff.mpr ha).trans ?_
    rw [smallestStronglyDense_apply]; exact iInf_le _ (a ∈ s)
  have h2 : ({a} : Set α) ≤ s ⇨ FrameHom.ofProp (Set α) (a ∈ s) := by
    rw [le_himp_iff]; rintro x ⟨rfl, hxs⟩
    have htop : (⊤ : Set α) ≤ FrameHom.ofProp (Set α) (x ∈ s) := by
      rw [FrameHom.ofProp_apply]; exact le_iSup (fun _ : x ∈ s ↦ (⊤ : Set α)) hxs
    exact htop trivial
  have hau : a ∈ FrameHom.ofProp (Set α) (a ∈ s) := ((le_inf h1 h2).trans himp_inf_le) rfl
  rw [FrameHom.ofProp_apply] at hau
  have hsub : ({a} : Set α) ⊓ (⨆ (_ : a ∈ s), (⊤ : Set α)) ≤ s := by
    rw [inf_iSup_eq]; exact iSup_le fun has ↦ inf_le_left.trans (Set.singleton_subset_iff.mpr has)
  exact hsub ⟨rfl, hau⟩

end Nucleus

namespace Sublocale

section StrongDensityAndTransfer

variable {Ω L : Type*} [Order.Frame Ω] [Order.Frame L]

/-- A sublocale `S : Sublocale L` is *strongly dense* relative to `η : FrameHom Ω L` if
`Set.range η ⊆ (S : Set L)`. -/
def IsStronglyDense (η : FrameHom Ω L) (S : Sublocale L) : Prop := Set.range η ⊆ (S : Set L)

lemma isStronglyDense_def (η : FrameHom Ω L) (S : Sublocale L) :
    IsStronglyDense η S = (Set.range η ⊆ (S : Set L)) := by rfl

@[simp, grind =] lemma isStronglyDense_iff {η : FrameHom Ω L} {S : Sublocale L} :
    IsStronglyDense η S ↔ Set.range η ⊆ (S : Set L) := Iff.rfl

/-- Elementwise membership characterization `∀ p, η p ∈ S` of
`PaperLib.Sublocale.IsStronglyDense`. -/
theorem isStronglyDense_iff_forall_mem {η : FrameHom Ω L} {S : Sublocale L} :
    IsStronglyDense η S ↔ ∀ p : Ω, η p ∈ S := Set.range_subset_iff

/-- `S` is strongly dense relative to `η` if and only if `S.toNucleus` is strongly dense. -/
theorem isStronglyDense_iff_toNucleus {η : FrameHom Ω L} {S : Sublocale L} :
    IsStronglyDense η S ↔ Nucleus.IsStronglyDense η S.toNucleus := by
  rw [isStronglyDense_iff, ← S.range_toNucleus, Nucleus.isStronglyDense_iff_range_subset]

/-- `⊤ : Sublocale L` is strongly dense relative to every `η : FrameHom Ω L`. -/
theorem isStronglyDense_top (η : FrameHom Ω L) : IsStronglyDense η (⊤ : Sublocale L) :=
  isStronglyDense_iff_forall_mem.mpr fun p ↦ _root_.Sublocale.mem_top (η p)

/-- On a strongly dense sublocale `S`, `inducedFrameHom S η p` coerces in `L` to `η p`. -/
theorem coe_inducedFrameHom_of_isStronglyDense {η : FrameHom Ω L} {S : Sublocale L}
    (hS : IsStronglyDense η S) (p : Ω) : (inducedFrameHom S η p : L) = η p := by
  rw [coe_inducedFrameHom_apply, isStronglyDense_iff_toNucleus.mp hS p]

/-- Constructively, every strongly dense sublocale `S` relative to `η` is dense (`⊥ ∈ S`). -/
theorem IsStronglyDense.isDense {η : FrameHom Ω L} {S : Sublocale L}
    (hS : IsStronglyDense η S) : S.IsDense :=
  _root_.Sublocale.isDense_toNucleus_iff.mp (isStronglyDense_iff_toNucleus.mp hS).isDense

/-- In classical logic, `PaperLib.Sublocale.IsStronglyDense (PaperLib.FrameHom.ofProp L) S` holds
iff `S.IsDense`. -/
theorem isStronglyDense_ofProp_iff_isDense {S : Sublocale L} :
    IsStronglyDense (FrameHom.ofProp L) S ↔ S.IsDense := by
  rw [isStronglyDense_iff_toNucleus, Nucleus.isStronglyDense_ofProp_iff_isDense,
    _root_.Sublocale.isDense_toNucleus_iff]

/-- The smallest strongly dense sublocale of `(L, η)`, defined as `generated (Set.range η)`. -/
def smallestStronglyDense (η : FrameHom Ω L) : Sublocale L := generated (Set.range η)

lemma smallestStronglyDense_def (η : FrameHom Ω L) :
    smallestStronglyDense η = generated (Set.range η) := by rfl

@[simp, grind =] theorem toNucleus_smallestStronglyDense (η : FrameHom Ω L) :
    (smallestStronglyDense η).toNucleus = Nucleus.smallestStronglyDense η := by
  rw [smallestStronglyDense_def, toNucleus_generated, Nucleus.smallestStronglyDense_def]

/-- `smallestStronglyDense η ≤ S` holds if and only if `S` is strongly dense relative to `η`. -/
theorem smallestStronglyDense_le_iff {η : FrameHom Ω L} {S : Sublocale L} :
    smallestStronglyDense η ≤ S ↔ IsStronglyDense η S := by
  rw [smallestStronglyDense_def, generated_le_iff, isStronglyDense_iff]

/-- `PaperLib.Sublocale.smallestStronglyDense η` is strongly dense relative to `η`. -/
theorem isStronglyDense_smallestStronglyDense (η : FrameHom Ω L) :
    IsStronglyDense η (smallestStronglyDense η) := smallestStronglyDense_le_iff.mp le_rfl

/-- `PaperLib.Sublocale.smallestStronglyDense η` is the least strongly dense sublocale of
`(L, η)`. -/
theorem isLeast_smallestStronglyDense (η : FrameHom Ω L) :
    IsLeast { S : Sublocale L | IsStronglyDense η S } (smallestStronglyDense η) :=
  ⟨isStronglyDense_smallestStronglyDense η, fun _ hS ↦ smallestStronglyDense_le_iff.mpr hS⟩

/-- In classical logic, `smallestStronglyDense (PaperLib.FrameHom.ofProp L)` equals
`Sublocale.booleanization`. -/
theorem smallestStronglyDense_ofProp_eq_booleanization :
    smallestStronglyDense (FrameHom.ofProp L) = _root_.Sublocale.booleanization := by
  refine le_antisymm ?_ ?_ <;>
    rw [← _root_.Sublocale.toNucleus_le_toNucleus, _root_.Sublocale.toNucleus_booleanization,
      toNucleus_smallestStronglyDense, Nucleus.smallestStronglyDense_ofProp_eq_doubleNegation]

/-- Forward overtness transfer: if `S` is strongly dense relative to `η` and `pos ⊣ η`, then
`fun x : S ↦ pos (x : L)` is left adjoint to `inducedFrameHom S η`. -/
theorem IsStronglyDense.galoisConnection_induced {η : FrameHom Ω L} {S : Sublocale L}
    {pos : L → Ω} (hS : IsStronglyDense η S) (hgc : GaloisConnection pos η) :
    GaloisConnection (fun x : S ↦ pos (x : L)) (inducedFrameHom S η) := fun x p ↦ by
  rw [hgc (x : L) p, ← Subtype.coe_le_coe, coe_inducedFrameHom_of_isStronglyDense hS]

/-- Converse overtness transfer: if `S` is strongly dense relative to `η` and `posS` is left
adjoint to `inducedFrameHom S η`, then `fun x : L ↦ posS (quotientFrameHom S x)` is left adjoint to
`η`. -/
theorem IsStronglyDense.galoisConnection_of_induced {η : FrameHom Ω L} {S : Sublocale L}
    {posS : S → Ω} (hS : IsStronglyDense η S)
    (hgcS : GaloisConnection posS (inducedFrameHom S η)) :
    GaloisConnection (fun x : L ↦ posS (quotientFrameHom S x)) η := fun x p ↦ by
  rw [hgcS, ← Subtype.coe_le_coe, coe_quotientFrameHom_apply, coe_inducedFrameHom_apply]
  exact (isStronglyDense_iff_toNucleus.mp hS).apply_le_apply_iff x p

/-- Overtness invariance along strongly dense sublocales. -/
theorem IsStronglyDense.isOvertLocaleOver_iff {η : FrameHom Ω L} {S : Sublocale L}
    (hS : IsStronglyDense η S) :
    Order.IsOvertLocaleOver η ↔ Order.IsOvertLocaleOver (inducedFrameHom S η) := by
  rw [Order.isOvertLocaleOver_iff, Order.isOvertLocaleOver_iff]
  exact ⟨fun ⟨pos, hgc⟩ ↦ ⟨_, hS.galoisConnection_induced hgc⟩,
    fun ⟨posS, hgcS⟩ ↦ ⟨_, hS.galoisConnection_of_induced hgcS⟩⟩

/-- When `(L, η)` is overt over `Ω`, `PaperLib.Sublocale.smallestStronglyDense η` is the least
overt, strongly dense sublocale of `(L, η)`. -/
theorem isLeast_smallestStronglyDense_of_isOvertLocaleOver {η : FrameHom Ω L}
    (h : Order.IsOvertLocaleOver η) : IsLeast
      { T : Sublocale L | IsStronglyDense η T ∧ Order.IsOvertLocaleOver (inducedFrameHom T η) }
      (smallestStronglyDense η) :=
  ⟨⟨isStronglyDense_smallestStronglyDense η,
    (isStronglyDense_smallestStronglyDense η).isOvertLocaleOver_iff.mp h⟩,
    fun _ hT ↦ smallestStronglyDense_le_iff.mpr hT.1⟩

end StrongDensityAndTransfer

/-- Constructively, on `α → Ω`, `smallestStronglyDense (PaperLib.Order.piConstFrameHom Ω α)`
equals `⊤`. -/
theorem smallestStronglyDense_piConstFrameHom (Ω α : Type*) [Order.Frame Ω] :
    smallestStronglyDense (Order.piConstFrameHom Ω α) = ⊤ := by
  rw [eq_top_iff, ← _root_.Sublocale.toNucleus_le_toNucleus, toNucleus_smallestStronglyDense,
    Nucleus.smallestStronglyDense_piConstFrameHom, toNucleus_top]

/-- Constructively, on `Set α`, `smallestStronglyDense (PaperLib.FrameHom.ofProp (Set α))` equals
`⊤`. -/
theorem smallestStronglyDense_ofProp_set (α : Type*) :
    smallestStronglyDense (FrameHom.ofProp (Set α)) = ⊤ := by
  rw [eq_top_iff, ← _root_.Sublocale.toNucleus_le_toNucleus, toNucleus_smallestStronglyDense,
    Nucleus.smallestStronglyDense_ofProp_set, toNucleus_top]

end Sublocale

namespace Nucleus

/-- `j.toSublocale` is strongly dense relative to `η` if and only if `j` is strongly dense. -/
theorem isStronglyDense_toSublocale_iff {Ω L : Type*} [Order.Frame Ω] [Order.Frame L]
    {η : FrameHom Ω L} {j : Nucleus L} :
    Sublocale.IsStronglyDense η j.toSublocale ↔ IsStronglyDense η j := by
  rw [Sublocale.isStronglyDense_iff_toNucleus, j.toNucleus_toSublocale]

end Nucleus

namespace Order
section OvertAndClosure
variable {Ω L : Type*} [Order.Frame Ω] [Order.Frame L]

/-- Three-way characterization of overtness over `Ω`: `(L, η)` is overt iff every strongly dense
sublocale is overt, iff at least one strongly dense sublocale is overt. -/
theorem isOvertLocaleOver_tfae (η : FrameHom Ω L) :
    List.TFAE [IsOvertLocaleOver η,
      ∀ S : Sublocale L, Sublocale.IsStronglyDense η S →
        IsOvertLocaleOver (Sublocale.inducedFrameHom S η),
      ∃ S : Sublocale L, Sublocale.IsStronglyDense η S ∧
        IsOvertLocaleOver (Sublocale.inducedFrameHom S η)] := by
  rw [List.tfae_cons_cons, List.tfae_cons_cons]
  refine ⟨⟨fun h S hS ↦ hS.isOvertLocaleOver_iff.mp h, fun h ↦
    (Sublocale.isStronglyDense_top η).isOvertLocaleOver_iff.mpr
      (h ⊤ (Sublocale.isStronglyDense_top η))⟩,
    ⟨fun h ↦ ⟨⊤, Sublocale.isStronglyDense_top η, h ⊤ (Sublocale.isStronglyDense_top η)⟩,
      fun ⟨_, hSd, hSo⟩ _ hTd ↦ hTd.isOvertLocaleOver_iff.mp (hSd.isOvertLocaleOver_iff.mpr hSo)⟩,
    List.tfae_singleton _⟩

/-- `(L, η)` admits a least overt, strongly dense sublocale iff `(L, η)` is overt over `Ω`. -/
theorem exists_isLeast_isStronglyDense_and_isOvertLocaleOver_iff {η : FrameHom Ω L} :
    (∃ S : Sublocale L, IsLeast
      { T : Sublocale L | Sublocale.IsStronglyDense η T ∧
        IsOvertLocaleOver (Sublocale.inducedFrameHom T η) } S) ↔
      IsOvertLocaleOver η where
  mp := by rintro ⟨S, ⟨hSd, hSo⟩, -⟩; exact hSd.isOvertLocaleOver_iff.mpr hSo
  mpr h := ⟨Sublocale.smallestStronglyDense η,
    Sublocale.isLeast_smallestStronglyDense_of_isOvertLocaleOver h⟩

/-! ### Weak-regular core and characterization of overlap algebras -/

/-- The closure operator `x ↦ η (pos x)` on `L` induced by `pos ⊣ η`. -/
def overtClosureOperator {η : FrameHom Ω L} {pos : L → Ω}
    (hgc : GaloisConnection pos η) : ClosureOperator L :=
  ClosureOperator.mk' (fun x ↦ η (pos x))
    (fun _ _ hxy ↦ OrderHomClass.mono η (hgc.monotone_l hxy)) hgc.le_u_l
    (fun x ↦ OrderHomClass.mono η (hgc.l_u_le (pos x)))

lemma overtClosureOperator_def {η : FrameHom Ω L} {pos : L → Ω} (hgc : GaloisConnection pos η) :
    ⇑(overtClosureOperator hgc) = fun x : L ↦ η (pos x) := by rfl

@[simp, grind =] lemma overtClosureOperator_apply {η : FrameHom Ω L} {pos : L → Ω}
    (hgc : GaloisConnection pos η) (x : L) : overtClosureOperator hgc x = η (pos x) := by rfl

/-- The closed elements `Set.range (overtClosureOperator hgc)` coincide with `Set.range η`. -/
theorem range_overtClosureOperator {η : FrameHom Ω L} {pos : L → Ω}
    (hgc : GaloisConnection pos η) : Set.range (overtClosureOperator hgc) = Set.range η := by
  ext y; refine ⟨by rintro ⟨x, rfl⟩; exact ⟨pos x, rfl⟩, ?_⟩; rintro ⟨p, rfl⟩
  exact ⟨η p, le_antisymm (OrderHomClass.mono η (hgc.l_u_le p)) (hgc.le_u_l (η p))⟩

end OvertAndClosure
end Order

namespace Nucleus
section WeakRegularCore
variable {Ω L : Type*} [Order.Frame Ω] [Order.Frame L]

private lemma compl_compl_of_forall_sup_compl {H : Type*} [HeytingAlgebra H]
    (hBool : ∀ p : H, p ⊔ pᶜ = ⊤) (q : H) : qᶜᶜ = q := by
  refine le_antisymm ?_ le_compl_compl
  calc qᶜᶜ
    _ = qᶜᶜ ⊓ (q ⊔ qᶜ) := by rw [hBool q, inf_top_eq]
    _ = qᶜᶜ ⊓ q ⊔ qᶜᶜ ⊓ qᶜ := inf_sup_left qᶜᶜ q qᶜ
    _ ≤ q ⊔ ⊥ := sup_le_sup inf_le_right (by rw [compl_inf_self])
    _ = q := sup_bot_eq q

private lemma weakRegularCoreFun_apply {η : FrameHom Ω L} {pos : L → Ω}
    (hgc : GaloisConnection pos η) (w : L) :
    (⨅ z : L, z ⇨ η (pos (z ⊓ w))) = generated (Set.range (Order.overtClosureOperator hgc)) w :=
  (generated_range_closureOperator_apply (Order.overtClosureOperator hgc) w).symm

/-- The *weak-regular core* nucleus `R_X` on an overt `Ω`-locale `(L, η)` with `pos ⊣ η`, sending
`y ↦ ⨅ z : L, z ⇨ η (pos (z ⊓ y))`. -/
def weakRegularCore {η : FrameHom Ω L} {pos : L → Ω}
    (hgc : GaloisConnection pos η) : Nucleus L where
  toFun y := ⨅ z : L, z ⇨ η (pos (z ⊓ y))
  map_inf' x y := by
    rw [weakRegularCoreFun_apply hgc, weakRegularCoreFun_apply hgc, weakRegularCoreFun_apply hgc]
    exact _root_.Nucleus.map_inf
  idempotent' x := by
    rw [weakRegularCoreFun_apply hgc, weakRegularCoreFun_apply hgc]
    exact (_root_.Nucleus.idempotent x).le
  le_apply' x := by rw [weakRegularCoreFun_apply hgc]; exact _root_.Nucleus.le_apply

lemma weakRegularCore_def {η : FrameHom Ω L} {pos : L → Ω} (hgc : GaloisConnection pos η) :
    ⇑(weakRegularCore hgc) = fun y : L ↦ ⨅ z : L, z ⇨ η (pos (z ⊓ y)) := by rfl

@[simp, grind =] lemma weakRegularCore_apply {η : FrameHom Ω L} {pos : L → Ω}
    (hgc : GaloisConnection pos η) (y : L) :
    weakRegularCore hgc y = ⨅ z : L, z ⇨ η (pos (z ⊓ y)) := by rfl

/-- `weakRegularCore hgc` equals `generated (Set.range (Order.overtClosureOperator hgc))`. -/
theorem weakRegularCore_eq_generated_range_overtClosureOperator {η : FrameHom Ω L} {pos : L → Ω}
    (hgc : GaloisConnection pos η) :
    weakRegularCore hgc = generated (Set.range (Order.overtClosureOperator hgc)) :=
  _root_.Nucleus.ext (weakRegularCoreFun_apply hgc)

/-- `PaperLib.Nucleus.weakRegularCore hgc` coincides with
`PaperLib.Nucleus.smallestStronglyDense η`. -/
theorem weakRegularCore_eq_smallestStronglyDense {η : FrameHom Ω L} {pos : L → Ω}
    (hgc : GaloisConnection pos η) : weakRegularCore hgc = smallestStronglyDense η := by
  rw [weakRegularCore_eq_generated_range_overtClosureOperator,
    Order.range_overtClosureOperator, smallestStronglyDense_def]

/-- `PaperLib.Nucleus.weakRegularCore hgc` is strongly dense relative to `η`. -/
theorem isStronglyDense_weakRegularCore {η : FrameHom Ω L} {pos : L → Ω}
    (hgc : GaloisConnection pos η) : IsStronglyDense η (weakRegularCore hgc) :=
  weakRegularCore_eq_smallestStronglyDense hgc ▸ isStronglyDense_smallestStronglyDense η

/-- Order characterization `x ≤ weakRegularCore hgc y ↔ ∀ z, pos (z ⊓ x) ≤ pos (z ⊓ y)`. -/
theorem le_weakRegularCore_iff {η : FrameHom Ω L} {pos : L → Ω} (hgc : GaloisConnection pos η)
    {x y : L} : x ≤ weakRegularCore hgc y ↔ ∀ z : L, pos (z ⊓ x) ≤ pos (z ⊓ y) := by
  rw [weakRegularCore_apply, le_iInf_iff]
  exact forall_congr' fun z ↦ by rw [le_himp_iff, inf_comm x z, ← hgc]

/-- Join formula `weakRegularCore hgc y = sSup { x : L | ∀ z : L, pos (z ⊓ x) ≤ pos (z ⊓ y) }`. -/
theorem weakRegularCore_apply_eq_sSup {η : FrameHom Ω L} {pos : L → Ω}
    (hgc : GaloisConnection pos η) (y : L) :
    weakRegularCore hgc y = sSup { x : L | ∀ z : L, pos (z ⊓ x) ≤ pos (z ⊓ y) } :=
  le_antisymm (le_sSup ((le_weakRegularCore_iff hgc).mp le_rfl))
    (sSup_le fun _ hx ↦ (le_weakRegularCore_iff hgc).mpr hx)

/-- `weakRegularCore hgc a = a` holds iff `a` is weakly regular with respect to `pos`. -/
theorem weakRegularCore_eq_self_iff {η : FrameHom Ω L} {pos : L → Ω}
    (hgc : GaloisConnection pos η) {a : L} :
    weakRegularCore hgc a = a ↔ Order.IsWeaklyRegular pos a := by
  rw [Order.isWeaklyRegular_def, weakRegularCore_apply_eq_sSup hgc, eq_comm]

/-- Unconditionally, `weakRegularCore hgc ≤ Nucleus.doubleNegation`. -/
theorem weakRegularCore_le_doubleNegation {η : FrameHom Ω L} {pos : L → Ω}
    (hgc : GaloisConnection pos η) : weakRegularCore hgc ≤ _root_.Nucleus.doubleNegation :=
  _root_.Nucleus.isDense_iff_le_doubleNegation.mp (isStronglyDense_weakRegularCore hgc).isDense

/-- When every `p : Ω` satisfies `p ⊔ pᶜ = ⊤`, `weakRegularCore hgc` equals
`Nucleus.doubleNegation`. -/
theorem weakRegularCore_eq_doubleNegation_of_forall_sup_compl {η : FrameHom Ω L} {pos : L → Ω}
    (hBool : ∀ p : Ω, p ⊔ pᶜ = ⊤) (hgc : GaloisConnection pos η) :
    weakRegularCore hgc = _root_.Nucleus.doubleNegation := by
  refine le_antisymm (weakRegularCore_le_doubleNegation hgc) fun y ↦ ?_
  rw [_root_.Nucleus.doubleNegation_apply, le_weakRegularCore_iff hgc]
  have hfrob := Order.isFrobeniusOvertPos_of_forall_sup_compl hBool hgc
  intro z; let p : Ω := (pos (z ⊓ y))ᶜ
  have hbot₁ : pos (η p ⊓ (z ⊓ y)) = ⊥ := by rw [hfrob.frobenius, compl_inf_self]
  have hle : η p ⊓ z ≤ yᶜ := le_compl_iff_disjoint_right.mpr
    (disjoint_iff.mpr (by rw [inf_assoc]; exact (Order.pos_eq_bot_iff hgc _).mp hbot₁))
  have hbot₃ : η p ⊓ (z ⊓ yᶜᶜ) = ⊥ := by
    rw [← inf_assoc, ← le_bot_iff]; exact (inf_le_inf_right _ hle).trans_eq inf_compl_eq_bot
  have hbot₄ : p ⊓ pos (z ⊓ yᶜᶜ) = ⊥ := by rw [← hfrob.frobenius, hbot₃, hgc.l_bot]
  exact (le_compl_iff_disjoint_left.mpr (disjoint_iff.mpr hbot₄)).trans_eq
    (compl_compl_of_forall_sup_compl hBool _)

/-- Over a complete Boolean algebra `B`, `weakRegularCore hgc` equals `Nucleus.doubleNegation`. -/
theorem weakRegularCore_eq_doubleNegation {B : Type*} [CompleteBooleanAlgebra B] {η : FrameHom B L}
    {pos : L → B} (hgc : GaloisConnection pos η) :
    weakRegularCore hgc = _root_.Nucleus.doubleNegation :=
  weakRegularCore_eq_doubleNegation_of_forall_sup_compl (fun _ ↦ sup_compl_eq_top) hgc

/-- Over `Prop` (in classical logic), `weakRegularCore hgc` equals `Nucleus.doubleNegation`. -/
theorem weakRegularCore_ofProp_eq_doubleNegation {pos : L → Prop}
    (hgc : GaloisConnection pos (FrameHom.ofProp L)) :
    weakRegularCore hgc = _root_.Nucleus.doubleNegation := by
  rw [weakRegularCore_eq_smallestStronglyDense, smallestStronglyDense_ofProp_eq_doubleNegation]

/-- On `Fin 3` over `Ω = Fin 3`, `weakRegularCore PaperLib.Order.isFrobeniusOvertPos_id.gc` is
strictly smaller than `Nucleus.doubleNegation`. -/
theorem weakRegularCore_id_lt_doubleNegation_fin_three :
    weakRegularCore (Order.isFrobeniusOvertPos_id (L := Fin 3)).gc <
      (_root_.Nucleus.doubleNegation : Nucleus (Fin 3)) := by
  refine lt_of_le_of_ne (weakRegularCore_le_doubleNegation _) fun h ↦ ?_
  have h1 : weakRegularCore (Order.isFrobeniusOvertPos_id (L := Fin 3)).gc 1 = 1 :=
    (weakRegularCore_eq_self_iff _).mpr (Order.isOverlapAlgebra_id.isWeaklyRegular 1)
  have hc : (1 : Fin 3)ᶜ = ⊥ := (min_eq_bot.mp inf_compl_eq_bot).resolve_left (by decide)
  have h2 : (_root_.Nucleus.doubleNegation : Nucleus (Fin 3)) 1 = 2 := by
    rw [_root_.Nucleus.doubleNegation_apply, hc, compl_bot]; rfl
  have heq := DFunLike.congr_fun h 1; rw [h1, h2] at heq; exact absurd heq (by decide)

end WeakRegularCore
end Nucleus

namespace Sublocale
section WeakRegularCore
variable {Ω L : Type*} [Order.Frame Ω] [Order.Frame L]

/-- The *weak-regular core* sublocale `X_{R_X}` of an overt `Ω`-locale `(L, η)` with `pos ⊣ η`. -/
def weakRegularCore {η : FrameHom Ω L} {pos : L → Ω}
    (hgc : GaloisConnection pos η) : Sublocale L := (Nucleus.weakRegularCore hgc).toSublocale

lemma weakRegularCore_def {η : FrameHom Ω L} {pos : L → Ω} (hgc : GaloisConnection pos η) :
    weakRegularCore hgc = (Nucleus.weakRegularCore hgc).toSublocale := by rfl

@[simp, grind =] theorem toNucleus_weakRegularCore {η : FrameHom Ω L} {pos : L → Ω}
    (hgc : GaloisConnection pos η) :
    (weakRegularCore hgc).toNucleus = Nucleus.weakRegularCore hgc :=
  (Nucleus.weakRegularCore hgc).toNucleus_toSublocale

/-- `PaperLib.Sublocale.weakRegularCore hgc` coincides with
`PaperLib.Sublocale.smallestStronglyDense η`. -/
theorem weakRegularCore_eq_smallestStronglyDense {η : FrameHom Ω L} {pos : L → Ω}
    (hgc : GaloisConnection pos η) : weakRegularCore hgc = smallestStronglyDense η := by
  refine le_antisymm ?_ ?_ <;>
    rw [← _root_.Sublocale.toNucleus_le_toNucleus, toNucleus_weakRegularCore,
      toNucleus_smallestStronglyDense, Nucleus.weakRegularCore_eq_smallestStronglyDense]

/-- `PaperLib.Sublocale.weakRegularCore hgc` is strongly dense relative to `η`. -/
theorem isStronglyDense_weakRegularCore {η : FrameHom Ω L} {pos : L → Ω}
    (hgc : GaloisConnection pos η) : IsStronglyDense η (weakRegularCore hgc) :=
  weakRegularCore_eq_smallestStronglyDense hgc ▸ isStronglyDense_smallestStronglyDense η

/-- Membership in `PaperLib.Sublocale.weakRegularCore hgc` holds iff an element is weakly
regular. -/
@[simp, grind =] theorem mem_weakRegularCore_iff {η : FrameHom Ω L} {pos : L → Ω}
    (hgc : GaloisConnection pos η) {a : L} :
    a ∈ weakRegularCore hgc ↔ Order.IsWeaklyRegular pos a := by
  rw [weakRegularCore_def, ← Nucleus.weakRegularCore_eq_self_iff hgc,
    ← (Nucleus.weakRegularCore hgc).mem_range]; rfl

/-- Unconditionally, `Sublocale.booleanization ≤ weakRegularCore hgc`. -/
theorem booleanization_le_weakRegularCore {η : FrameHom Ω L} {pos : L → Ω}
    (hgc : GaloisConnection pos η) : _root_.Sublocale.booleanization ≤ weakRegularCore hgc :=
  _root_.Sublocale.isDense_iff_booleanization_le.mp (isStronglyDense_weakRegularCore hgc).isDense

/-- When every `p : Ω` satisfies `p ⊔ pᶜ = ⊤`, `weakRegularCore hgc` equals
`Sublocale.booleanization`. -/
theorem weakRegularCore_eq_booleanization_of_forall_sup_compl {η : FrameHom Ω L} {pos : L → Ω}
    (hBool : ∀ p : Ω, p ⊔ pᶜ = ⊤) (hgc : GaloisConnection pos η) :
    weakRegularCore hgc = _root_.Sublocale.booleanization := by
  refine le_antisymm ?_ (booleanization_le_weakRegularCore hgc)
  rw [← _root_.Sublocale.toNucleus_le_toNucleus, _root_.Sublocale.toNucleus_booleanization,
    toNucleus_weakRegularCore,
    Nucleus.weakRegularCore_eq_doubleNegation_of_forall_sup_compl hBool hgc]

/-- Over a complete Boolean algebra `B`, `weakRegularCore hgc` equals
`Sublocale.booleanization`. -/
theorem weakRegularCore_eq_booleanization {B : Type*} [CompleteBooleanAlgebra B] {η : FrameHom B L}
    {pos : L → B} (hgc : GaloisConnection pos η) :
    weakRegularCore hgc = _root_.Sublocale.booleanization :=
  weakRegularCore_eq_booleanization_of_forall_sup_compl (fun _ ↦ sup_compl_eq_top) hgc

/-- Over `Prop` (in classical logic), `weakRegularCore hgc` equals `Sublocale.booleanization`. -/
theorem weakRegularCore_ofProp_eq_booleanization {pos : L → Prop}
    (hgc : GaloisConnection pos (FrameHom.ofProp L)) :
    weakRegularCore hgc = _root_.Sublocale.booleanization := by
  rw [weakRegularCore_eq_smallestStronglyDense, smallestStronglyDense_ofProp_eq_booleanization]

/-- On `Fin 3` over `Ω = Fin 3`, `Sublocale.booleanization` is strictly below `weakRegularCore` for
`id`. -/
theorem booleanization_lt_weakRegularCore_id_fin_three :
    (_root_.Sublocale.booleanization : Sublocale (Fin 3)) <
      weakRegularCore (Order.isFrobeniusOvertPos_id (L := Fin 3)).gc :=
  lt_of_le_of_ne (booleanization_le_weakRegularCore _) fun h ↦
    Nucleus.weakRegularCore_id_lt_doubleNegation_fin_three.ne <| by
      rw [← toNucleus_weakRegularCore, ← h, _root_.Sublocale.toNucleus_booleanization]

/-- `fun x : weakRegularCore hgc ↦ pos (x : L)` is left adjoint to
`inducedFrameHom (weakRegularCore hgc) η`. -/
theorem galoisConnection_weakRegularCore {η : FrameHom Ω L} {pos : L → Ω}
    (hgc : GaloisConnection pos η) : GaloisConnection (fun x : weakRegularCore hgc ↦ pos (x : L))
      (inducedFrameHom (weakRegularCore hgc) η) :=
  (isStronglyDense_weakRegularCore hgc).galoisConnection_induced hgc

/-- `PaperLib.Sublocale.weakRegularCore hgc` is always an overlap algebra over `Ω`. -/
theorem isOverlapAlgebra_weakRegularCore {η : FrameHom Ω L} {pos : L → Ω}
    (hgc : GaloisConnection pos η) :
    Order.IsOverlapAlgebra (fun x : weakRegularCore hgc ↦ pos (x : L)) := by
  rw [Order.isOverlapAlgebra_iff]; intro x y h; rw [← Subtype.coe_le_coe]
  have hy : Nucleus.weakRegularCore hgc y.1 = y.1 :=
    (Nucleus.weakRegularCore_eq_self_iff hgc).mpr ((mem_weakRegularCore_iff hgc).mp y.2)
  have hx : Nucleus.weakRegularCore hgc x.1 = x.1 :=
    (Nucleus.weakRegularCore_eq_self_iff hgc).mpr ((mem_weakRegularCore_iff hgc).mp x.2)
  rw [← hy, Nucleus.le_weakRegularCore_iff hgc]
  have hposR : ∀ u : L, pos (Nucleus.weakRegularCore hgc u) = pos u :=
    congrFun ((Nucleus.isStronglyDense_iff_pos_comp_eq hgc).mp
      (Nucleus.isStronglyDense_weakRegularCore hgc))
  intro w; let z : weakRegularCore hgc := ⟨Nucleus.weakRegularCore hgc w, w, rfl⟩
  calc pos (w ⊓ x.1)
    _ = pos (Nucleus.weakRegularCore hgc (w ⊓ x.1)) := (hposR (w ⊓ x.1)).symm
    _ = pos (Nucleus.weakRegularCore hgc w ⊓ x.1) := by rw [_root_.Nucleus.map_inf, hx]
    _ = pos ((z ⊓ x : weakRegularCore hgc) : L) := rfl
    _ ≤ pos ((z ⊓ y : weakRegularCore hgc) : L) := h z
    _ = pos (Nucleus.weakRegularCore hgc w ⊓ y.1) := rfl
    _ = pos (Nucleus.weakRegularCore hgc (w ⊓ y.1)) := by rw [← hy, ← _root_.Nucleus.map_inf, hy]
    _ = pos (w ⊓ y.1) := hposR (w ⊓ y.1)

end WeakRegularCore

end Sublocale

namespace Order

section CoreCharacterization

variable {Ω L : Type*} [Order.Frame Ω] [Order.Frame L]

/-- `(L, pos)` is an overlap algebra iff `PaperLib.Nucleus.weakRegularCore hgc = ⊥`. -/
theorem isOverlapAlgebra_iff_weakRegularCore_eq_bot {η : FrameHom Ω L} {pos : L → Ω}
    (hgc : GaloisConnection pos η) : IsOverlapAlgebra pos ↔ Nucleus.weakRegularCore hgc = ⊥ := by
  rw [isOverlapAlgebra_def, _root_.Nucleus.ext_iff]
  simp_rw [← Nucleus.weakRegularCore_eq_self_iff hgc, _root_.Nucleus.bot_apply]

/-- `(L, pos)` is an overlap algebra iff `PaperLib.Nucleus.smallestStronglyDense η = ⊥`. -/
theorem isOverlapAlgebra_iff_smallestStronglyDense_eq_bot {η : FrameHom Ω L} {pos : L → Ω}
    (hgc : GaloisConnection pos η) :
    IsOverlapAlgebra pos ↔ Nucleus.smallestStronglyDense η = ⊥ := by
  rw [isOverlapAlgebra_iff_weakRegularCore_eq_bot hgc,
    Nucleus.weakRegularCore_eq_smallestStronglyDense]

/-- `(L, pos)` is an overlap algebra iff `PaperLib.Sublocale.weakRegularCore hgc = ⊤`. -/
theorem isOverlapAlgebra_iff_sublocale_weakRegularCore_eq_top {η : FrameHom Ω L} {pos : L → Ω}
    (hgc : GaloisConnection pos η) : IsOverlapAlgebra pos ↔ Sublocale.weakRegularCore hgc = ⊤ := by
  rw [isOverlapAlgebra_iff_weakRegularCore_eq_bot hgc, ← le_bot_iff, eq_top_iff,
    ← _root_.Sublocale.toNucleus_le_toNucleus, Sublocale.toNucleus_weakRegularCore,
    Sublocale.toNucleus_top]

/-- `(L, pos)` is an overlap algebra iff `PaperLib.Sublocale.smallestStronglyDense η = ⊤`. -/
theorem isOverlapAlgebra_iff_sublocale_smallestStronglyDense_eq_top {η : FrameHom Ω L}
    {pos : L → Ω} (hgc : GaloisConnection pos η) :
    IsOverlapAlgebra pos ↔ Sublocale.smallestStronglyDense η = ⊤ := by
  rw [isOverlapAlgebra_iff_sublocale_weakRegularCore_eq_top hgc,
    Sublocale.weakRegularCore_eq_smallestStronglyDense]

end CoreCharacterization

/-! ### Boolean obstruction for overt and pointed locales -/

/-- Boolean obstruction via `Ω`-linearity (`SupBotHom` version): if `L` is Boolean (`x ⊔ xᶜ = ⊤`)
and `F : SupBotHom L Ω` satisfies `F ⊤ = ⊤` and `F (η p ⊓ x) = p ⊓ F x`, then `p ⊔ pᶜ = ⊤` for all
`p : Ω`. -/
theorem sup_compl_eq_top_of_boolean_of_omegaLinear {Ω L : Type*} [Order.Frame Ω] [Order.Frame L]
    (η : FrameHom Ω L) (hBool : ∀ x : L, x ⊔ xᶜ = ⊤) (F : SupBotHom L Ω) (hFtop : F ⊤ = ⊤)
    (hLin : ∀ (p : Ω) (x : L), F (η p ⊓ x) = p ⊓ F x) (p : Ω) : p ⊔ pᶜ = ⊤ := by
  have hFp : F (η p) = p := by rw [← inf_top_eq (η p), hLin p ⊤, hFtop, inf_top_eq]
  have hFcompl : F (η p)ᶜ ≤ pᶜ := le_compl_iff_disjoint_left.mpr <| disjoint_iff.mpr <| by
    rw [← hLin p (η p)ᶜ, inf_compl_eq_bot, map_bot]
  rw [eq_top_iff]
  calc (⊤ : Ω)
    _ = F (η p ⊔ (η p)ᶜ) := by rw [hBool (η p), hFtop]
    _ = p ⊔ F (η p)ᶜ := by rw [map_sup, hFp]
    _ ≤ p ⊔ pᶜ := sup_le_sup_left hFcompl p

/-- Boolean obstruction via `Ω`-linearity (`sSupHom` version). -/
theorem sup_compl_eq_top_of_boolean_of_sSupHom_omegaLinear {Ω L : Type*} [Order.Frame Ω]
    [Order.Frame L] (η : FrameHom Ω L) (hBool : ∀ x : L, x ⊔ xᶜ = ⊤) (F : sSupHom L Ω)
    (hFtop : F ⊤ = ⊤) (hLin : ∀ (p : Ω) (x : L), F (η p ⊓ x) = p ⊓ F x) (p : Ω) : p ⊔ pᶜ = ⊤ :=
  sup_compl_eq_top_of_boolean_of_omegaLinear η hBool
    { toFun := F, map_sup' := map_sup F, map_bot' := map_bot F } hFtop hLin p

/-- Boolean obstruction for Frobenius-overt Boolean `Ω`-locales with `pos ⊤ = ⊤`. -/
theorem sup_compl_eq_top_of_boolean_of_frobenius_pos_top {Ω L : Type*} [Order.Frame Ω]
    [Order.Frame L] {η : FrameHom Ω L} {pos : L → Ω} (hBool : ∀ x : L, x ⊔ xᶜ = ⊤)
    (hfrob : IsFrobeniusOvertPos η pos) (hpostop : pos ⊤ = ⊤) (p : Ω) : p ⊔ pᶜ = ⊤ :=
  sup_compl_eq_top_of_boolean_of_omegaLinear η hBool
    { toFun := pos, map_sup' := fun _ _ ↦ hfrob.gc.l_sup, map_bot' := hfrob.gc.l_bot }
    hpostop hfrob.frobenius p

/-- Boolean obstruction for pointed Boolean `Ω`-locales (`ξ : FrameHom L Ω` with `ξ ∘ η = id`). -/
theorem sup_compl_eq_top_of_boolean_of_frameHom_retraction {Ω L : Type*} [Order.Frame Ω]
    [Order.Frame L] {η : FrameHom Ω L} (hBool : ∀ x : L, x ⊔ xᶜ = ⊤) (ξ : FrameHom L Ω)
    (hξη : ∀ p : Ω, ξ (η p) = p) (p : Ω) : p ⊔ pᶜ = ⊤ :=
  sup_compl_eq_top_of_boolean_of_omegaLinear η hBool
    { toFun := ξ, map_sup' := map_sup ξ, map_bot' := map_bot ξ }
    (map_top ξ) (fun q x ↦ by change ξ (η q ⊓ x) = q ⊓ ξ x; rw [map_inf, hξη q]) p

/-- Constructively (without classical choice in the proof; `Classical.choice` enters only through
`(⊤ : Prop)` synthesizing `Prop.instBooleanAlgebra` in the statement type), if a Boolean frame `L`
(`∀ x, x ⊔ xᶜ = ⊤`) admits `F : sSupHom L Prop` with `F ⊤`, then the frame `Prop` is Boolean
(`p ⊔ pᶜ = ⊤` for all `p`). -/
theorem sup_compl_eq_top_of_boolean_sSupHom_prop {L : Type*} [Order.Frame L]
    (hBool : ∀ x : L, x ⊔ xᶜ = ⊤) (F : sSupHom L Prop) (hFtop : F ⊤) (p : Prop) :
    p ⊔ pᶜ = ⊤ := by
  refine eq_top_iff.mpr fun _ ↦ ?_
  let u : L := sSup { x : L | x = ⊤ ∧ p }
  have hFbot : ¬ F ⊥ := fun hFb ↦ by
    have hemp : F (sSup (∅ : Set L)) := by rwa [sSup_empty]
    rw [map_sSup, sSup_Prop_eq] at hemp; rcases hemp with ⟨_, ⟨_, hx, _⟩, -⟩; exact hx
  have hFu : F u → p := fun h ↦ by
    rw [map_sSup, sSup_Prop_eq] at h; rcases h with ⟨_, ⟨_, ⟨-, hp⟩, -⟩, -⟩; exact hp
  have hFuc : F uᶜ → ¬ p := fun h hp ↦ by
    have hutop : u = ⊤ := eq_top_iff.mpr (le_sSup ⟨rfl, hp⟩)
    rw [hutop, compl_top] at h; exact hFbot h
  have hpair : F (sSup ({u, uᶜ} : Set L)) := by rwa [sSup_pair, hBool u]
  rw [map_sSup, sSup_Prop_eq] at hpair; rcases hpair with ⟨_, ⟨x, hx, rfl⟩, hFx⟩
  rcases hx with rfl | hx'
  · exact Or.inl (hFu hFx)
  · rw [Set.mem_singleton_iff] at hx'; exact Or.inr (hFuc (hx' ▸ hFx))

/-- Constructively (without classical choice in the proof; `Classical.choice` enters only through
`(⊤ : Prop)` synthesizing `Prop.instBooleanAlgebra` in the statement type), if a Boolean frame `L`
(`∀ x, x ⊔ xᶜ = ⊤`) admits `pos : L → Prop` left adjoint to `fun p : Prop ↦ ⨆ (_ : p), (⊤ : L)`
with `pos ⊤`, then `p ⊔ pᶜ = ⊤` holds for every `p : Prop`. -/
theorem sup_compl_eq_top_of_boolean_gc_prop {L : Type*} [Order.Frame L]
    (hBool : ∀ x : L, x ⊔ xᶜ = ⊤) {pos : L → Prop}
    (hgc : GaloisConnection pos (fun p : Prop ↦ ⨆ (_ : p), (⊤ : L)))
    (hpostop : pos ⊤) (p : Prop) : p ⊔ pᶜ = ⊤ :=
  sup_compl_eq_top_of_boolean_sSupHom_prop hBool
    ⟨pos, fun _ ↦ hgc.l_sSup.trans sSup_image.symm⟩ hpostop p

/-- Constructively (without classical choice in the proof; `Classical.choice` enters only through
`(⊤ : Prop)` synthesizing `Prop.instBooleanAlgebra` in the statement type), if an overt Boolean
frame `L` (`∀ x, x ⊔ xᶜ = ⊤`) with `pos ⊣ PaperLib.FrameHom.ofProp L` satisfies `pos ⊤`, then
`p ⊔ pᶜ = ⊤` holds for every `p : Prop`. -/
theorem sup_compl_eq_top_of_boolean_overt_prop {L : Type*} [Order.Frame L]
    (hBool : ∀ x : L, x ⊔ xᶜ = ⊤) {pos : L → Prop}
    (hgc : GaloisConnection pos (FrameHom.ofProp L)) (hpostop : pos ⊤) (p : Prop) :
    p ⊔ pᶜ = ⊤ :=
  sup_compl_eq_top_of_boolean_sSupHom_prop hBool
    ⟨pos, fun _ ↦ hgc.l_sSup.trans sSup_image.symm⟩ hpostop p

/-- Constructively (without classical choice in the proof; `Classical.choice` enters only through
`(⊤ : Prop)` synthesizing `Prop.instBooleanAlgebra` in the statement type), if a Boolean frame `L`
(`∀ x, x ⊔ xᶜ = ⊤`) has a localic point `ξ : FrameHom L Prop`, then `p ⊔ pᶜ = ⊤` holds for every
`p : Prop`. -/
theorem sup_compl_eq_top_of_boolean_pt_prop {L : Type*} [Order.Frame L]
    (hBool : ∀ x : L, x ⊔ xᶜ = ⊤) (ξ : FrameHom L Prop) (p : Prop) : p ⊔ pᶜ = ⊤ :=
  sup_compl_eq_top_of_boolean_sSupHom_prop hBool ⟨ξ.toFun, ξ.map_sSup'⟩
    (show ξ.toFun ⊤ from ξ.map_top'.symm ▸ trivial) p

/-! ### Sharpness counterexamples on `Fin 3` and `Bool` -/

/-- The frame homomorphism `Fin 3 → Bool` sending `0, 1 ↦ false` and `2 ↦ true`. -/
def finThreeToBoolDropMidFrameHom : FrameHom (Fin 3) Bool where
  toFun p := decide (p = 2)
  map_inf' p q := by fin_cases p <;> fin_cases q <;> decide
  map_top' := by decide
  map_sSup' A := by
    by_cases h2 : (2 : Fin 3) ∈ A
    · have himg : true ∈ (fun p : Fin 3 ↦ decide (p = 2)) '' A := ⟨2, h2, rfl⟩
      rw [eq_top_iff.mpr (le_sSup h2), eq_top_iff.mpr (le_sSup himg)]; rfl
    · have hle : sSup A ≤ 1 := sSup_le fun a ha ↦ by
        fin_cases a <;> [decide; decide; exact absurd ha h2]
      have hne : sSup A ≠ 2 := fun heq ↦ absurd (heq ▸ hle : (2 : Fin 3) ≤ 1) (by decide)
      have hB : sSup ((fun p : Fin 3 ↦ decide (p = 2)) '' A) ≤ false := sSup_le fun b hb ↦ by
        rcases hb with ⟨a, ha, rfl⟩; simp [show a ≠ 2 from fun h ↦ h2 (h ▸ ha)]
      rw [decide_eq_false hne]; exact (le_bot_iff.mp hB).symm

lemma finThreeToBoolDropMidFrameHom_def :
    ⇑finThreeToBoolDropMidFrameHom = fun p : Fin 3 ↦ decide (p = 2) := by rfl

@[simp, grind =] lemma finThreeToBoolDropMidFrameHom_apply (p : Fin 3) :
    finThreeToBoolDropMidFrameHom p = decide (p = 2) := by rfl

/-- Left adjoint `Bool → Fin 3` (`false ↦ 0`, `true ↦ 2`) to `finThreeToBoolDropMidFrameHom`. -/
def finThreeBoolDropMidPos (b : Bool) : Fin 3 := if b then 2 else 0

lemma finThreeBoolDropMidPos_def :
    finThreeBoolDropMidPos = fun b : Bool ↦ if b then (2 : Fin 3) else 0 := by rfl

@[simp, grind =] lemma finThreeBoolDropMidPos_apply (b : Bool) :
    finThreeBoolDropMidPos b = if b then 2 else 0 := by rfl

/-- Sharpness witness (i): `Bool` over `Fin 3` along `finThreeToBoolDropMidFrameHom` is an overt
Boolean `Fin 3`-locale with `pos ⊤ = ⊤`, yet Frobenius fails and `Fin 3` is not Boolean. -/
theorem obstruction_witness_non_frobenius_fin_three :
    GaloisConnection finThreeBoolDropMidPos finThreeToBoolDropMidFrameHom ∧
      finThreeBoolDropMidPos ⊤ = ⊤ ∧ (∀ b : Bool, b ⊔ bᶜ = ⊤) ∧
      ¬ IsFrobeniusOvertPos finThreeToBoolDropMidFrameHom finThreeBoolDropMidPos ∧
      ¬ ∀ p : Fin 3, p ⊔ pᶜ = ⊤ := by
  refine ⟨fun b p ↦ ?_, rfl, fun _ ↦ sup_compl_eq_top, ?_, not_forall_sup_compl_eq_top_fin_three⟩
  · cases b <;> fin_cases p <;> decide
  · rw [isFrobeniusOvertPos_iff]; rintro ⟨-, hfrob⟩; exact absurd (hfrob 1 true) (by decide)

/-- The frame homomorphism `Fin 3 → Bool` sending `0 ↦ false` and `1, 2 ↦ true`. -/
def finThreeToBoolPosFrameHom : FrameHom (Fin 3) Bool where
  toFun p := decide (1 ≤ p)
  map_inf' p q := by fin_cases p <;> fin_cases q <;> decide
  map_top' := by decide
  map_sSup' A := by
    by_cases h1 : ∃ a ∈ A, (1 : Fin 3) ≤ a
    · obtain ⟨a, haA, ha1⟩ := h1
      have himg : true ∈ (fun p : Fin 3 ↦ decide (1 ≤ p)) '' A := ⟨a, haA, decide_eq_true ha1⟩
      rw [decide_eq_true (ha1.trans (le_sSup haA)), eq_top_iff.mpr (le_sSup himg)]; rfl
    · push Not at h1
      have hle : sSup A ≤ 0 := sSup_le fun a ha ↦ by
        fin_cases a <;>
          [decide; exact absurd (h1 1 ha) (by decide); exact absurd (h1 2 ha) (by decide)]
      have hne : ¬ (1 : Fin 3) ≤ sSup A := fun h ↦ absurd (h.trans hle) (by decide)
      have hB : sSup ((fun p : Fin 3 ↦ decide (1 ≤ p)) '' A) ≤ false := sSup_le fun b hb ↦ by
        rcases hb with ⟨a, ha, rfl⟩; simp [not_le.mpr (h1 a ha)]
      rw [decide_eq_false hne]; exact (le_bot_iff.mp hB).symm

lemma finThreeToBoolPosFrameHom_def :
    ⇑finThreeToBoolPosFrameHom = fun p : Fin 3 ↦ decide (1 ≤ p) := by rfl

@[simp, grind =] lemma finThreeToBoolPosFrameHom_apply (p : Fin 3) :
    finThreeToBoolPosFrameHom p = decide (1 ≤ p) := by rfl

/-- Left adjoint `Bool → Fin 3` (`false ↦ 0`, `true ↦ 1`) to
`PaperLib.Order.finThreeToBoolPosFrameHom`. -/
def finThreeBoolLowerPos (b : Bool) : Fin 3 := if b then 1 else 0

lemma finThreeBoolLowerPos_def :
    finThreeBoolLowerPos = fun b : Bool ↦ if b then (1 : Fin 3) else 0 := by rfl

@[simp, grind =] lemma finThreeBoolLowerPos_apply (b : Bool) :
    finThreeBoolLowerPos b = if b then 1 else 0 := by rfl

/-- Sharpness witness (ii): `Bool` over `Fin 3` along `finThreeToBoolPosFrameHom` is a
Frobenius-overt Boolean `Fin 3`-locale, yet `pos ⊤ ≠ ⊤` and `Fin 3` is not Boolean. -/
theorem obstruction_witness_pos_top_ne_top_fin_three :
    IsFrobeniusOvertPos finThreeToBoolPosFrameHom finThreeBoolLowerPos ∧
      (∀ b : Bool, b ⊔ bᶜ = ⊤) ∧ finThreeBoolLowerPos ⊤ ≠ ⊤ ∧ ¬ ∀ p : Fin 3, p ⊔ pᶜ = ⊤ := by
  refine ⟨?_, fun _ ↦ sup_compl_eq_top, by decide, not_forall_sup_compl_eq_top_fin_three⟩
  rw [isFrobeniusOvertPos_iff]; refine ⟨fun b p ↦ ?_, fun p b ↦ ?_⟩
  · cases b <;> fin_cases p <;> decide
  · fin_cases p <;> cases b <;> decide

/-- Sharpness witness (iii): `Fin 3` over `Fin 3` along `FrameHom.id (Fin 3)` is both
Frobenius-overt with `pos ⊤ = ⊤` and pointed via `ξ = FrameHom.id (Fin 3)`, yet neither `L = Fin 3`
nor `Ω = Fin 3` is Boolean. -/
theorem obstruction_witness_non_boolean_id_fin_three :
    IsFrobeniusOvertPos (FrameHom.id (Fin 3)) (id : Fin 3 → Fin 3) ∧
      (id : Fin 3 → Fin 3) ⊤ = ⊤ ∧
      (∀ p : Fin 3, FrameHom.id (Fin 3) (FrameHom.id (Fin 3) p) = p) ∧
      ¬ ∀ x : Fin 3, x ⊔ xᶜ = ⊤ :=
  ⟨isFrobeniusOvertPos_id, rfl, fun _ ↦ rfl, not_forall_sup_compl_eq_top_fin_three⟩

end Order

end PaperLib

