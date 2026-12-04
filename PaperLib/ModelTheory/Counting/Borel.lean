module

public import PaperLib.ModelTheory.Encoding.RelationalConfiguration.Cylinder
public import TauCeti.ModelTheory.Counting.EquivalenceRelation
public import TauCeti.ModelTheory.Counting.Scattered.Concentration
public import TauCeti.ModelTheory.Counting.Vaught

import TauCeti.ModelTheory.Counting.PureSet
import TauCeti.ModelTheory.Counting.Scattered.AnalyticSplits
import TauCeti.ModelTheory.Counting.Scattered.SentenceSplits
import TauCeti.ModelTheory.Counting.Scattered.Thin

/-!
# Carrier Invariance, Borel Isomorphism, and Level Concentration

This module develops carrier-invariant back-and-forth scatteredness on arbitrary relational
configuration spaces (`IsBFScattered`, quotient equivalences `Equiv.quotientIsoSetoidOnEquiv` and
`Equiv.quotientBfEquivSetoidOnEquiv`, countable-union closure, and disjunction closure of
`IsThinOnNatModels`), the four-way `List.TFAE` characterization of Borel restricted isomorphism on
model classes with its unconditional `HasVaughtDichotomy` and `HasVaughtCount` consequences, and
the four-way splitting characterization and coherent $\aleph_1$-large branch structure
(`ConcentratedAtBFLevels.largeBFClass`) of concentrated thin sentences.

## Main declarations

- `TauCeti.RelationalConfiguration.IsBFScattered`, `isBFScattered_nat_iff`,
  `isBFScattered_image_configurationHomeomorph_iff`, `isBFScattered_modelsOf_iff`
- `Equiv.modelsOfEquiv`, `Equiv.quotientIsoSetoidOnEquiv`,
  `Equiv.quotientBfEquivSetoidOnEquiv`, `Equiv.lift_mk_quotient_isoSetoidOn_eq`
- `TauCeti.RelationalConfiguration.IsBFScattered.of_countable_isoClasses`,
  `IsBFScattered.mono`, `IsBFScattered.union`, `IsBFScattered.iUnion`,
  `TauCeti.BFScattered.union`, `TauCeti.BFScattered.iUnion`,
  `TauCeti.IsThinOnNatModels.sup`, `TauCeti.IsThinOnNatModels.iSup`
- `TauCeti.RelationalConfiguration.isBFScattered_modelsOf_int_empty_top`,
  `TauCeti.RelationalConfiguration.not_isBFScattered_modelsOf_int_equivalenceRelationSentence`
- `TauCeti.RelationalConfiguration.measurableSet_comap_isoSetoid_tfae`,
  `TauCeti.RelationalConfiguration.measurableSet_isoSetoidOn_nat_tfae`,
  `measurableSet_setOf_isoSetoidOn_nat_iff_exists_eq_bfEquivSetoidOn`,
  `TauCeti.hasVaughtDichotomy_of_measurableSet_isoSetoidOn`,
  `TauCeti.hasVaughtCount_of_measurableSet_isoSetoidOn`
- `TauCeti.concentratedAtBFLevels_modelsOf_tfae`,
  `TauCeti.concentratedAtBFLevels_modelsOf_iff_forall_sentence_split`,
  `TauCeti.ConcentratedAtBFLevels.existsUnique_uncountable_bfEquivSetoidOn`,
  `TauCeti.ConcentratedAtBFLevels.largeBFClass`,
  `TauCeti.ConcentratedAtBFLevels.countable_quotient_ne_largeBFClass`,
  `TauCeti.ConcentratedAtBFLevels.mk_quotient_largeBFClass_eq_aleph_one`,
  `TauCeti.ConcentratedAtBFLevels.mk_eq_of_le_of_not_countable`,
  `TauCeti.ConcentratedAtBFLevels.mk_eq_largeBFClass_of_le`
-/

@[expose] public section

universe u v w w' w'' o uι

open Cardinal FirstOrder FirstOrder.Language MeasureTheory Ordinal Set

/-! ### Section 1: Carrier-invariant back-and-forth scatteredness and countable-union closure -/

namespace Equiv

open PaperLib.Equiv TauCeti TauCeti.RelationalConfiguration

section CarrierQuotientEquiv

variable {L : Language.{u, v}} [L.IsRelational] {V : Type w} {W : Type w'} {X : Type w''}
variable {ι : Type uι}

/-- A bijection `e : V ≃ W` of carriers induces an explicit bijection between the model classes
`modelsOf (V := V) φ` and `modelsOf (V := W) φ` via `PaperLib.Equiv.configurationHomeomorph e`. -/
def modelsOfEquiv (e : V ≃ W) (φ : L.SentenceInf ι) :
    modelsOf (V := V) φ ≃ modelsOf (V := W) φ where
  toFun c := ⟨configurationHomeomorph e c.1,
    mem_modelsOf.mpr ((realize_configurationHomeomorph e c.1 φ).mpr (mem_modelsOf.mp c.2))⟩
  invFun d := ⟨configurationHomeomorph e.symm d.1,
    mem_modelsOf.mpr ((realize_configurationHomeomorph e.symm d.1 φ).mpr (mem_modelsOf.mp d.2))⟩
  left_inv c := Subtype.ext <|
    (congrArg (fun f : RelationalConfiguration L W ≃ₜ _ ↦ f (configurationHomeomorph e c.1))
      (configurationHomeomorph_symm e).symm).trans
      ((configurationHomeomorph e).symm_apply_apply c.1)
  right_inv d := Subtype.ext <|
    (congrArg (configurationHomeomorph e)
      (congrArg (fun f : RelationalConfiguration L W ≃ₜ _ ↦ f d.1)
        (configurationHomeomorph_symm e).symm)).trans
      ((configurationHomeomorph e).apply_symm_apply d.1)

/-- Unfolding identity for `Equiv.modelsOfEquiv`. -/
theorem modelsOfEquiv_def (e : V ≃ W) (φ : L.SentenceInf ι) (c : modelsOf (V := V) φ) :
    e.modelsOfEquiv φ c = ⟨configurationHomeomorph e c.1,
      mem_modelsOf.mpr ((realize_configurationHomeomorph e c.1 φ).mpr (mem_modelsOf.mp c.2))⟩ :=
  (rfl)

/-- Coercion of `e.modelsOfEquiv φ c` to `RelationalConfiguration L W` equals
`PaperLib.Equiv.configurationHomeomorph e c.1`. -/
@[simp, grind =]
theorem coe_modelsOfEquiv (e : V ≃ W) (φ : L.SentenceInf ι) (c : modelsOf (V := V) φ) :
    ((e.modelsOfEquiv φ c : modelsOf (V := W) φ) : RelationalConfiguration L W) =
      configurationHomeomorph e c.1 := (rfl)

/-- The inverse of `e.modelsOfEquiv φ` is `e.symm.modelsOfEquiv φ`. -/
@[simp]
theorem modelsOfEquiv_symm (e : V ≃ W) (φ : L.SentenceInf ι) :
    (e.modelsOfEquiv φ).symm = e.symm.modelsOfEquiv φ := (rfl)

/-- The identity equivalence induces the identity bijection on `modelsOf (V := V) φ`. -/
@[simp]
theorem modelsOfEquiv_refl (φ : L.SentenceInf ι) :
    (Equiv.refl V).modelsOfEquiv φ = Equiv.refl _ :=
  Equiv.ext fun _ ↦ Subtype.ext <| by simp

/-- Functoriality of `Equiv.modelsOfEquiv` under composition of carrier bijections. -/
theorem modelsOfEquiv_trans (e : V ≃ W) (f : W ≃ X) (φ : L.SentenceInf ι) :
    (e.trans f).modelsOfEquiv φ = (e.modelsOfEquiv φ).trans (f.modelsOfEquiv φ) :=
  Equiv.ext fun _ ↦ Subtype.ext <| by simp [configurationHomeomorph_trans e f]

/-- **Canonical isomorphism-quotient equivalence across bijective carriers.** Any bijection
`e : V ≃ W` induces an explicit bijection between `Quotient (isoSetoidOn V φ)` and
`Quotient (isoSetoidOn W φ)`. -/
def quotientIsoSetoidOnEquiv (e : V ≃ W) (φ : L.SentenceInf ι) :
    Quotient (isoSetoidOn V φ) ≃ Quotient (isoSetoidOn W φ) :=
  Quotient.congr (e.modelsOfEquiv φ) fun c d ↦ by
    rw [isoSetoidOn_apply, isoSetoidOn_apply, coe_modelsOfEquiv, coe_modelsOfEquiv,
      isoSetoid_configurationHomeomorph_iff e]

/-- Unfolding identity for `Equiv.quotientIsoSetoidOnEquiv`. -/
theorem quotientIsoSetoidOnEquiv_def (e : V ≃ W) (φ : L.SentenceInf ι) :
    e.quotientIsoSetoidOnEquiv φ =
      Quotient.congr (e.modelsOfEquiv φ) (fun c d ↦ by
        rw [isoSetoidOn_apply, isoSetoidOn_apply, coe_modelsOfEquiv, coe_modelsOfEquiv,
          isoSetoid_configurationHomeomorph_iff e]) := (rfl)

/-- Action of `e.quotientIsoSetoidOnEquiv φ` on a quotient class `⟦c⟧`. -/
@[simp, grind =]
theorem quotientIsoSetoidOnEquiv_mk (e : V ≃ W) (φ : L.SentenceInf ι)
    (c : modelsOf (V := V) φ) :
    e.quotientIsoSetoidOnEquiv φ ⟦c⟧ = ⟦e.modelsOfEquiv φ c⟧ :=
  Quotient.congr_mk _ _ c

/-- The inverse of `e.quotientIsoSetoidOnEquiv φ` is `e.symm.quotientIsoSetoidOnEquiv φ`. -/
@[simp]
theorem quotientIsoSetoidOnEquiv_symm (e : V ≃ W) (φ : L.SentenceInf ι) :
    (e.quotientIsoSetoidOnEquiv φ).symm = e.symm.quotientIsoSetoidOnEquiv φ :=
  Equiv.ext fun q ↦ Quotient.inductionOn q fun _ ↦ (e.quotientIsoSetoidOnEquiv φ).injective <| by
    rw [Equiv.apply_symm_apply, quotientIsoSetoidOnEquiv_mk, quotientIsoSetoidOnEquiv_mk,
      ← modelsOfEquiv_symm, Equiv.apply_symm_apply]

/-- The identity bijection induces the identity equivalence on `Quotient (isoSetoidOn V φ)`. -/
@[simp]
theorem quotientIsoSetoidOnEquiv_refl (φ : L.SentenceInf ι) :
    (Equiv.refl V).quotientIsoSetoidOnEquiv φ = Equiv.refl _ :=
  Equiv.ext fun q ↦ Quotient.inductionOn q fun _ ↦ by simp

/-- Functoriality of `Equiv.quotientIsoSetoidOnEquiv` under composition of carrier bijections. -/
theorem quotientIsoSetoidOnEquiv_trans (e : V ≃ W) (f : W ≃ X) (φ : L.SentenceInf ι) :
    (e.trans f).quotientIsoSetoidOnEquiv φ =
      (e.quotientIsoSetoidOnEquiv φ).trans (f.quotientIsoSetoidOnEquiv φ) :=
  Equiv.ext fun q ↦ Quotient.inductionOn q fun _ ↦ by simp [modelsOfEquiv_trans]

/-- **Universe-polymorphic cardinal invariance of fixed-carrier model counts.** Any bijection
`e : V ≃ W` identifies the lifted cardinalities of `Quotient (isoSetoidOn V φ)` and
`Quotient (isoSetoidOn W φ)`. -/
theorem lift_mk_quotient_isoSetoidOn_eq (e : V ≃ W) (φ : L.SentenceInf ι) :
    Cardinal.lift.{max v w'} #(Quotient (isoSetoidOn V φ)) =
      Cardinal.lift.{max v w} #(Quotient (isoSetoidOn W φ)) :=
  Cardinal.mk_congr_lift (e.quotientIsoSetoidOnEquiv φ)

/-- Same-universe cardinal invariance of `Quotient (isoSetoidOn V φ)` along a bijection. -/
theorem mk_quotient_isoSetoidOn_eq {V₁ W₁ : Type w} (e : V₁ ≃ W₁) (φ : L.SentenceInf ι) :
    #(Quotient (isoSetoidOn V₁ φ)) = #(Quotient (isoSetoidOn W₁ φ)) :=
  Cardinal.mk_congr (e.quotientIsoSetoidOnEquiv φ)

/-- Countability of fixed-carrier isomorphism quotients is invariant under carrier bijections. -/
theorem countable_quotient_isoSetoidOn_iff (e : V ≃ W) (φ : L.SentenceInf ι) :
    Countable (Quotient (isoSetoidOn V φ)) ↔ Countable (Quotient (isoSetoidOn W φ)) :=
  (e.quotientIsoSetoidOnEquiv φ).countable_iff

/-- **Canonical back-and-forth level quotient equivalence across bijective carriers.** Any
bijection `e : V ≃ W` induces an explicit bijection between `Quotient (bfEquivSetoidOn V φ α)` and
`Quotient (bfEquivSetoidOn W φ α)` at every ordinal depth `α`. -/
def quotientBfEquivSetoidOnEquiv (e : V ≃ W) (φ : L.SentenceInf ι) (α : Ordinal.{o}) :
    Quotient (bfEquivSetoidOn V φ α) ≃ Quotient (bfEquivSetoidOn W φ α) :=
  Quotient.congr (e.modelsOfEquiv φ) fun c d ↦ by
    rw [bfEquivSetoidOn_apply, bfEquivSetoidOn_apply, coe_modelsOfEquiv, coe_modelsOfEquiv,
      bfEquivSetoid_configurationHomeomorph_iff e]

/-- Unfolding identity for `Equiv.quotientBfEquivSetoidOnEquiv`. -/
theorem quotientBfEquivSetoidOnEquiv_def (e : V ≃ W) (φ : L.SentenceInf ι) (α : Ordinal.{o}) :
    e.quotientBfEquivSetoidOnEquiv φ α =
      Quotient.congr (e.modelsOfEquiv φ) (fun c d ↦ by
        rw [bfEquivSetoidOn_apply, bfEquivSetoidOn_apply, coe_modelsOfEquiv, coe_modelsOfEquiv,
          bfEquivSetoid_configurationHomeomorph_iff e]) := (rfl)

/-- Action of `e.quotientBfEquivSetoidOnEquiv φ α` on a quotient class `⟦c⟧`. -/
@[simp, grind =]
theorem quotientBfEquivSetoidOnEquiv_mk (e : V ≃ W) (φ : L.SentenceInf ι) (α : Ordinal.{o})
    (c : modelsOf (V := V) φ) :
    e.quotientBfEquivSetoidOnEquiv φ α ⟦c⟧ = ⟦e.modelsOfEquiv φ c⟧ :=
  Quotient.congr_mk _ _ c

/-- The inverse of `e.quotientBfEquivSetoidOnEquiv φ α` is
`e.symm.quotientBfEquivSetoidOnEquiv φ α`. -/
@[simp]
theorem quotientBfEquivSetoidOnEquiv_symm (e : V ≃ W) (φ : L.SentenceInf ι) (α : Ordinal.{o}) :
    (e.quotientBfEquivSetoidOnEquiv φ α).symm = e.symm.quotientBfEquivSetoidOnEquiv φ α :=
  Equiv.ext fun q ↦ Quotient.inductionOn q fun _ ↦
    (e.quotientBfEquivSetoidOnEquiv φ α).injective <| by
      rw [Equiv.apply_symm_apply, quotientBfEquivSetoidOnEquiv_mk,
        quotientBfEquivSetoidOnEquiv_mk, ← modelsOfEquiv_symm, Equiv.apply_symm_apply]

/-- The identity bijection induces the identity equivalence on
`Quotient (bfEquivSetoidOn V φ α)`. -/
@[simp]
theorem quotientBfEquivSetoidOnEquiv_refl (φ : L.SentenceInf ι) (α : Ordinal.{o}) :
    (Equiv.refl V).quotientBfEquivSetoidOnEquiv φ α = Equiv.refl _ :=
  Equiv.ext fun q ↦ Quotient.inductionOn q fun _ ↦ by simp

/-- Functoriality of `Equiv.quotientBfEquivSetoidOnEquiv` under composition of bijections. -/
theorem quotientBfEquivSetoidOnEquiv_trans (e : V ≃ W) (f : W ≃ X) (φ : L.SentenceInf ι)
    (α : Ordinal.{o}) :
    (e.trans f).quotientBfEquivSetoidOnEquiv φ α =
      (e.quotientBfEquivSetoidOnEquiv φ α).trans (f.quotientBfEquivSetoidOnEquiv φ α) :=
  Equiv.ext fun q ↦ Quotient.inductionOn q fun _ ↦ by simp [modelsOfEquiv_trans]

/-- Universe-polymorphic cardinal invariance of `Quotient (bfEquivSetoidOn V φ α)` along a
bijection `e : V ≃ W`. -/
theorem lift_mk_quotient_bfEquivSetoidOn_eq (e : V ≃ W) (φ : L.SentenceInf ι)
    (α : Ordinal.{o}) :
    Cardinal.lift.{max v w'} #(Quotient (bfEquivSetoidOn V φ α)) =
      Cardinal.lift.{max v w} #(Quotient (bfEquivSetoidOn W φ α)) :=
  Cardinal.mk_congr_lift (e.quotientBfEquivSetoidOnEquiv φ α)

/-- Countability of depth-`α` back-and-forth quotients is invariant under carrier bijections. -/
theorem countable_quotient_bfEquivSetoidOn_iff (e : V ≃ W) (φ : L.SentenceInf ι)
    (α : Ordinal.{o}) :
    Countable (Quotient (bfEquivSetoidOn V φ α)) ↔
      Countable (Quotient (bfEquivSetoidOn W φ α)) :=
  (e.quotientBfEquivSetoidOnEquiv φ α).countable_iff

end CarrierQuotientEquiv

end Equiv

namespace TauCeti.RelationalConfiguration

section GeneralBFScattered

open PaperLib.Equiv

variable {L : Language.{u, v}} [L.IsRelational]

/-- **Back-and-forth scatteredness on an arbitrary carrier `V`.** A set `K` of relational
configurations on `V` is back-and-forth scattered if at every countable ordinal depth `α < ω₁` (in
universe `0`), the restriction of `bfEquivSetoid L V α` to `K` has countably many classes. -/
def IsBFScattered {V : Type w} (K : Set (RelationalConfiguration L V)) : Prop :=
  ∀ α : Ordinal.{0}, α < ω₁ →
    Countable (Quotient ((bfEquivSetoid L V α).comap (Subtype.val : K → _)))

/-- Unfolding identity for `IsBFScattered`. -/
theorem isBFScattered_def {V : Type w} (K : Set (RelationalConfiguration L V)) :
    IsBFScattered K =
      (∀ α : Ordinal.{0}, α < ω₁ →
        Countable (Quotient ((bfEquivSetoid L V α).comap (Subtype.val : K → _)))) := (rfl)

/-- Propositional unfolding equivalence for `IsBFScattered`. -/
@[grind =]
theorem isBFScattered_iff {V : Type w} {K : Set (RelationalConfiguration L V)} :
    IsBFScattered K ↔
      ∀ α : Ordinal.{0}, α < ω₁ →
        Countable (Quotient ((bfEquivSetoid L V α).comap (Subtype.val : K → _))) := Iff.rfl

/-- `K` is back-and-forth scattered if and only if its image in `Quotient (bfEquivSetoid L V α)` is
countable for every `α < ω₁`. -/
theorem isBFScattered_iff_countable_image {V : Type w} {K : Set (RelationalConfiguration L V)} :
    IsBFScattered K ↔
      ∀ α : Ordinal.{0}, α < ω₁ → (Quotient.mk (bfEquivSetoid L V α) '' K).Countable := by
  simp only [isBFScattered_iff, Setoid.countable_quotient_comap_val_iff]

/-- Direct elimination of `IsBFScattered` at a countable ordinal level `α < ω₁`. -/
theorem IsBFScattered.countable_quotient {V : Type w} {K : Set (RelationalConfiguration L V)}
    (hK : IsBFScattered K) {α : Ordinal.{0}} (hα : α < ω₁) :
    Countable (Quotient ((bfEquivSetoid L V α).comap (Subtype.val : K → _))) :=
  hK α hα

/-- On `V = ℕ`, `IsBFScattered` coincides literally with `TauCeti.BFScattered`. -/
@[simp, grind =]
theorem isBFScattered_nat_iff {K : Set (RelationalConfiguration L ℕ)} :
    IsBFScattered K ↔ TauCeti.BFScattered K :=
  TauCeti.bfScattered_iff.symm

/-- The empty set of relational configurations on any carrier `V` is back-and-forth scattered. -/
@[simp]
theorem isBFScattered_empty {V : Type w} :
    IsBFScattered (∅ : Set (RelationalConfiguration L V)) :=
  isBFScattered_iff_countable_image.mpr fun _ _ ↦ by simp

/-- Every singleton set of relational configurations on `V` is back-and-forth scattered. -/
@[simp]
theorem isBFScattered_singleton {V : Type w} (c : RelationalConfiguration L V) :
    IsBFScattered ({c} : Set (RelationalConfiguration L V)) :=
  isBFScattered_iff_countable_image.mpr fun _ _ ↦ by simp

private theorem isBFScattered_image_of_equiv {V : Type w} {W : Type w'} (e : V ≃ W)
    {K : Set (RelationalConfiguration L V)} (hK : IsBFScattered K) :
    IsBFScattered (configurationHomeomorph e '' K) := by
  rw [isBFScattered_iff_countable_image] at hK ⊢
  intro α hα
  let g : Quotient (bfEquivSetoid L V α) → Quotient (bfEquivSetoid L W α) :=
    Quotient.map (configurationHomeomorph e) fun c d hcd ↦
      (bfEquivSetoid_configurationHomeomorph_iff e (α := α)).mpr hcd
  refine ((hK α hα).image g).mono ?_
  rintro _ ⟨_, ⟨c, hc, rfl⟩, rfl⟩
  exact ⟨⟦c⟧, ⟨c, hc, rfl⟩, rfl⟩

/-- **Carrier-bijection invariance of `IsBFScattered`.** Pushing `K` forward along
`PaperLib.Equiv.configurationHomeomorph e` preserves and reflects back-and-forth scatteredness. -/
@[simp, grind =]
theorem isBFScattered_image_configurationHomeomorph_iff {V : Type w} {W : Type w'} (e : V ≃ W)
    {K : Set (RelationalConfiguration L V)} :
    IsBFScattered (configurationHomeomorph e '' K) ↔ IsBFScattered K := by
  refine ⟨fun h ↦ ?_, isBFScattered_image_of_equiv e⟩
  have hsym := isBFScattered_image_of_equiv e.symm h
  have heq : configurationHomeomorph e.symm '' (configurationHomeomorph e '' K) = K := by
    rw [← configurationHomeomorph_symm e]
    exact (configurationHomeomorph e).symm_image_image K
  rwa [heq] at hsym

/-- Pulling a set of configurations back along `PaperLib.Equiv.configurationHomeomorph e` preserves
and reflects back-and-forth scatteredness. -/
@[simp, grind =]
theorem isBFScattered_preimage_configurationHomeomorph_iff {V : Type w} {W : Type w'} (e : V ≃ W)
    {K : Set (RelationalConfiguration L W)} :
    IsBFScattered (configurationHomeomorph e ⁻¹' K) ↔ IsBFScattered K := by
  rw [← isBFScattered_image_configurationHomeomorph_iff e,
    Set.image_preimage_eq _ (configurationHomeomorph e).surjective]

/-- **Carrier-bijection invariance of model-class scatteredness.** For any bijection `e : V ≃ W`
and sentence `φ`, `modelsOf (V := V) φ` is back-and-forth scattered if and only if
`modelsOf (V := W) φ` is back-and-forth scattered. -/
theorem isBFScattered_modelsOf_iff {V : Type w} {W : Type w'} {ι : Type uι} (e : V ≃ W)
    (φ : L.SentenceInf ι) :
    IsBFScattered (modelsOf (V := V) φ) ↔ IsBFScattered (modelsOf (V := W) φ) := by
  rw [← image_configurationHomeomorph_modelsOf e φ,
    isBFScattered_image_configurationHomeomorph_iff]

/-- Any set `K` meeting only countably many isomorphism classes is back-and-forth scattered on `V`,
since isomorphism refines every back-and-forth level. -/
theorem IsBFScattered.of_countable_isoClasses {V : Type w}
    {K : Set (RelationalConfiguration L V)}
    [Countable (Quotient ((isoSetoid L V).comap (Subtype.val : K → _)))] :
    IsBFScattered K := by
  intro α _
  have hle : (isoSetoid L V).comap (Subtype.val : K → _) ≤
      (bfEquivSetoid L V α).comap Subtype.val :=
    fun _ _ h ↦ isoSetoid_le_bfEquivSetoid α h
  exact (Setoid.map_of_le_surjective hle).countable

/-- Downward monotonicity: subsets of back-and-forth scattered sets are back-and-forth scattered. -/
theorem IsBFScattered.mono {V : Type w} {K' K : Set (RelationalConfiguration L V)}
    (h : K' ⊆ K) (hK : IsBFScattered K) :
    IsBFScattered K' :=
  isBFScattered_iff_countable_image.mpr fun α hα ↦
    (isBFScattered_iff_countable_image.mp hK α hα).mono (image_mono h)

/-- Binary-union closure of `IsBFScattered` on any carrier `V`. -/
theorem IsBFScattered.union {V : Type w} {K₁ K₂ : Set (RelationalConfiguration L V)}
    (h₁ : IsBFScattered K₁) (h₂ : IsBFScattered K₂) :
    IsBFScattered (K₁ ∪ K₂) := by
  rw [isBFScattered_iff_countable_image] at h₁ h₂ ⊢
  intro α hα
  rw [image_union]
  exact (h₁ α hα).union (h₂ α hα)

/-- **Countable-union closure of `IsBFScattered`.** A countable indexed union of back-and-forth
scattered sets on `V` is back-and-forth scattered. -/
theorem IsBFScattered.iUnion {V : Type w} {J : Sort*} [Countable J]
    {Ks : J → Set (RelationalConfiguration L V)} (h : ∀ j, IsBFScattered (Ks j)) :
    IsBFScattered (⋃ j, Ks j) := by
  rw [isBFScattered_iff_countable_image]
  intro α hα
  rw [image_iUnion]
  exact Set.countable_iUnion fun j ↦ isBFScattered_iff_countable_image.mp (h j) α hα

/-- Countable `sUnion` closure of `IsBFScattered` on any carrier `V`. -/
theorem IsBFScattered.sUnion {V : Type w} {S : Set (Set (RelationalConfiguration L V))}
    (hS : S.Countable) (h : ∀ K ∈ S, IsBFScattered K) :
    IsBFScattered (⋃₀ S) := by
  have : Countable S := hS.to_subtype
  rw [sUnion_eq_iUnion]
  exact IsBFScattered.iUnion fun K ↦ h K.1 K.2

/-- **Positive `[Nontrivial]` witness on `ℤ`.** Over `Language.empty`, the model class
`modelsOf (V := ℤ) ⊤` of countably infinite pure sets on `ℤ` is back-and-forth scattered. -/
theorem isBFScattered_modelsOf_int_empty_top :
    IsBFScattered (modelsOf (V := ℤ) (⊤ : Language.empty.Sentenceω)) := by
  let e : ℤ ≃ ℕ := Denumerable.eqv ℤ
  rw [isBFScattered_modelsOf_iff e, isBFScattered_nat_iff]
  have h1 : #(Quotient (isoSetoidOn ℕ (⊤ : Language.empty.Sentenceω))) ≤ ℵ₀ := by
    rw [TauCeti.mk_quotient_isoSetoidOn_empty_top]
    exact one_le_aleph0
  have : Countable (Quotient (isoSetoidOn ℕ (⊤ : Language.empty.Sentenceω))) :=
    mk_le_aleph0_iff.mp h1
  exact TauCeti.BFScattered.of_countable_isoClasses

/-- **Negative `[Nontrivial]` witness on `ℤ`.** Over `Language.graph`, the model class
`modelsOf (V := ℤ) equivalenceRelationSentence` of equivalence relations on `ℤ` is not
back-and-forth scattered. -/
theorem not_isBFScattered_modelsOf_int_equivalenceRelationSentence :
    ¬ IsBFScattered (modelsOf (V := ℤ) TauCeti.equivalenceRelationSentence) := by
  let e : ℤ ≃ ℕ := Denumerable.eqv ℤ
  rw [isBFScattered_modelsOf_iff e, isBFScattered_nat_iff]
  intro hscat
  exact hscat.not_hasCantorAntichainOn
    TauCeti.hasCantorAntichainOn_modelsOf_equivalenceRelationSentence

end GeneralBFScattered

end TauCeti.RelationalConfiguration

namespace TauCeti

open RelationalConfiguration

section NatClosure

variable {L : Language.{u, v}} [L.IsRelational]

/-- Binary-union closure of `TauCeti.BFScattered` on `ℕ`. -/
theorem BFScattered.union {K₁ K₂ : Set (RelationalConfiguration L ℕ)}
    (h₁ : BFScattered K₁) (h₂ : BFScattered K₂) :
    BFScattered (K₁ ∪ K₂) :=
  isBFScattered_nat_iff.mp
    ((isBFScattered_nat_iff.mpr h₁).union (isBFScattered_nat_iff.mpr h₂))

/-- Countable-union closure of `TauCeti.BFScattered` on `ℕ`. -/
theorem BFScattered.iUnion {J : Sort*} [Countable J]
    {Ks : J → Set (RelationalConfiguration L ℕ)} (h : ∀ j, BFScattered (Ks j)) :
    BFScattered (⋃ j, Ks j) :=
  isBFScattered_nat_iff.mp
    (IsBFScattered.iUnion fun j ↦ isBFScattered_nat_iff.mpr (h j))

/-- **Binary disjunction closure of thinness on `ℕ`-models.** Over a relational language with
countably many relation symbols of each arity and countable branching `ι`, `IsThinOnNatModels` is
closed under `φ ⊔ ψ`. -/
theorem IsThinOnNatModels.sup [∀ n, Countable (L.Relations n)] {ι : Type uι} [Countable ι]
    {φ ψ : L.SentenceInf ι} (hφ : IsThinOnNatModels φ) (hψ : IsThinOnNatModels ψ) :
    IsThinOnNatModels (φ ⊔ ψ) := by
  rw [← bfScattered_modelsOf_iff_isThinOnNatModels, modelsOf_sup]
  exact (bfScattered_modelsOf_iff_isThinOnNatModels.mpr hφ).union
    (bfScattered_modelsOf_iff_isThinOnNatModels.mpr hψ)

/-- **Countable indexed disjunction closure of thinness on `ℕ`-models.** Over a relational language
with countably many relation symbols of each arity and countable branching `ι`, `IsThinOnNatModels`
is closed under `BoundedFormulaInf.iSup φs`. -/
theorem IsThinOnNatModels.iSup [∀ n, Countable (L.Relations n)] {ι : Type uι} [Countable ι]
    {φs : ι → L.SentenceInf ι} (h : ∀ j, IsThinOnNatModels (φs j)) :
    IsThinOnNatModels (BoundedFormulaInf.iSup φs) := by
  rw [← bfScattered_modelsOf_iff_isThinOnNatModels, modelsOf_iSup]
  exact BFScattered.iUnion fun j ↦ bfScattered_modelsOf_iff_isThinOnNatModels.mpr (h j)

end NatClosure

end TauCeti

/-! ### Section 2: Borel isomorphism on model classes and unconditional Vaught dichotomy -/

namespace TauCeti.RelationalConfiguration

section BorelIsomorphism

variable {L : Language.{u, v}} [L.IsRelational] [∀ n, Countable (L.Relations n)]

/-- **Four-way characterization of Borel restricted isomorphism on a Borel configuration set.**
On a countable carrier `V` in a relational language with countably many relation symbols of each
arity, for any Borel set `K : Set (RelationalConfiguration L V)`, the following are equivalent:
1. `{p : K × K | (isoSetoid L V).comap Subtype.val p.1 p.2}` is Borel in `K × K`;
2. `{p | p.1 ∈ K ∧ p.2 ∈ K ∧ ¬ isoSetoid L V p.1 p.2}` is analytic in the ambient product;
3. `(isoSetoid L V).comap Subtype.val = (bfEquivSetoid L V β).comap Subtype.val` on `K` for some
   countable ordinal `β < ω₁` (in ordinal universe `o`);
4. `(isoSetoid L V).comap Subtype.val = (bfEquivSetoid L V γ).comap Subtype.val` on `K` for all
   `γ ≥ β` above some `β < ω₁`. -/
theorem measurableSet_comap_isoSetoid_tfae {V : Type w} [Countable V]
    {K : Set (RelationalConfiguration L V)} (hK : MeasurableSet K) :
    List.TFAE
      [MeasurableSet {p : K × K | (isoSetoid L V).comap Subtype.val p.1 p.2},
        AnalyticSet {p : RelationalConfiguration L V × RelationalConfiguration L V |
          p.1 ∈ K ∧ p.2 ∈ K ∧ ¬ isoSetoid L V p.1 p.2},
        ∃ β : Ordinal.{o}, β < ω₁ ∧
          (isoSetoid L V).comap (Subtype.val : K → _) =
            (bfEquivSetoid L V β).comap Subtype.val,
        ∃ β : Ordinal.{o}, β < ω₁ ∧ ∀ γ : Ordinal.{o}, β ≤ γ →
          (isoSetoid L V).comap (Subtype.val : K → _) =
            (bfEquivSetoid L V γ).comap Subtype.val] := by
  tfae_have 1 → 2 := by
    intro h
    have hemb : MeasurableEmbedding
        (Prod.map (Subtype.val : K → _) (Subtype.val : K → _)) :=
      (MeasurableEmbedding.subtype_coe hK).prodMap (MeasurableEmbedding.subtype_coe hK)
    have himg : Prod.map (Subtype.val : K → _) (Subtype.val : K → _) ''
        {p : K × K | (isoSetoid L V).comap Subtype.val p.1 p.2}ᶜ =
        {p : RelationalConfiguration L V × RelationalConfiguration L V |
          p.1 ∈ K ∧ p.2 ∈ K ∧ ¬ isoSetoid L V p.1 p.2} := by
      ext ⟨c, d⟩
      simp only [mem_image, Prod.exists, mem_compl_iff, mem_ofPred_eq, Setoid.comap_rel,
        Prod.map_apply, Prod.mk.injEq, Subtype.exists]
      exact ⟨fun ⟨_, hx, _, hy, hnot, rfl, rfl⟩ ↦ ⟨hx, hy, hnot⟩,
        fun ⟨hc, hd, hnot⟩ ↦ ⟨c, hc, d, hd, hnot, rfl, rfl⟩⟩
    rw [← himg]
    exact (hemb.measurableSet_image' h.compl).analyticSet
  tfae_have 2 → 3 := by
    intro hS
    obtain ⟨β, hβ, hsep⟩ := exists_uniform_bfSeparation.{u, v, w, o} hS fun _ hp ↦ hp.2.2
    refine ⟨β, hβ, Setoid.ext fun x y ↦ ⟨fun h ↦ isoSetoid_le_bfEquivSetoid β h, fun hbf ↦ ?_⟩⟩
    by_contra hnot
    exact hsep (x.1, y.1) ⟨x.2, y.2, hnot⟩ hbf
  tfae_have 3 → 4 := by
    rintro ⟨β, hβ, heq⟩
    refine ⟨β, hβ, fun γ hβγ ↦ Setoid.ext fun x y ↦
      ⟨fun h ↦ isoSetoid_le_bfEquivSetoid γ h, fun hγ ↦ ?_⟩⟩
    have hβxy : (bfEquivSetoid L V β).comap Subtype.val x y :=
      bfEquivSetoid_anti hβγ hγ
    rwa [← heq] at hβxy
  tfae_have 4 → 1 := by
    rintro ⟨β, hβ, hγ⟩
    rw [hγ β le_rfl]
    exact (measurableSet_setOf_bfEquivSetoid hβ).preimage
      (measurable_subtype_coe.prodMap measurable_subtype_coe)
  tfae_finish

/-- Restricted isomorphism on a Borel subset `K` of a countable carrier `V` is Borel if and only if
it coincides with a single countable back-and-forth level `β < ω₁`. -/
theorem measurableSet_setOf_comap_isoSetoid_iff_exists_eq_bfEquivSetoid
    {V : Type w} [Countable V] {K : Set (RelationalConfiguration L V)} (hK : MeasurableSet K) :
    MeasurableSet {p : K × K | (isoSetoid L V).comap Subtype.val p.1 p.2} ↔
      ∃ β : Ordinal.{o}, β < ω₁ ∧
        (isoSetoid L V).comap (Subtype.val : K → _) =
          (bfEquivSetoid L V β).comap Subtype.val :=
  (measurableSet_comap_isoSetoid_tfae.{u, v, w, o} hK).out 1 3

/-- **Four-way characterization of Borel isomorphism on `ℕ`-model classes (`List.TFAE`).**
Over a relational language with countably many relation symbols of each arity, for a countable
branching index `ι` and any sentence `φ : L.SentenceInf ι`, the following are equivalent:
1. `{p : modelsOf (V := ℕ) φ × modelsOf (V := ℕ) φ | isoSetoidOn ℕ φ p.1 p.2}` is Borel;
2. `{p | p.1 ∈ modelsOf (V := ℕ) φ ∧ p.2 ∈ modelsOf (V := ℕ) φ ∧ ¬ isoSetoid L ℕ p.1 p.2}` is
   analytic in `RelationalConfiguration L ℕ × RelationalConfiguration L ℕ`;
3. `isoSetoidOn ℕ φ = bfEquivSetoidOn ℕ φ β` for some countable ordinal `β < ω₁` (in universe `0`);
4. there exists `β < ω₁` (in universe `0`) such that `isoSetoidOn ℕ φ = bfEquivSetoidOn ℕ φ γ` for
   every `γ ≥ β`. -/
theorem measurableSet_isoSetoidOn_nat_tfae {ι : Type uι} [Countable ι] (φ : L.SentenceInf ι) :
    List.TFAE
      [MeasurableSet {p : modelsOf (V := ℕ) φ × modelsOf (V := ℕ) φ |
          isoSetoidOn ℕ φ p.1 p.2},
        AnalyticSet {p : RelationalConfiguration L ℕ × RelationalConfiguration L ℕ |
          p.1 ∈ modelsOf (V := ℕ) φ ∧ p.2 ∈ modelsOf (V := ℕ) φ ∧ ¬ isoSetoid L ℕ p.1 p.2},
        ∃ β : Ordinal.{0}, β < ω₁ ∧ isoSetoidOn ℕ φ = bfEquivSetoidOn ℕ φ β,
        ∃ β : Ordinal.{0}, β < ω₁ ∧ ∀ γ : Ordinal.{0}, β ≤ γ →
          isoSetoidOn ℕ φ = bfEquivSetoidOn ℕ φ γ] :=
  measurableSet_comap_isoSetoid_tfae.{u, v, 0, 0} (measurableSet_modelsOf φ)

/-- Restricted isomorphism on `modelsOf (V := ℕ) φ` is Borel if and only if it coincides with
`bfEquivSetoidOn ℕ φ β` at some countable ordinal `β < ω₁`. -/
theorem measurableSet_setOf_isoSetoidOn_nat_iff_exists_eq_bfEquivSetoidOn
    {ι : Type uι} [Countable ι] (φ : L.SentenceInf ι) :
    MeasurableSet {p : modelsOf (V := ℕ) φ × modelsOf (V := ℕ) φ |
        isoSetoidOn ℕ φ p.1 p.2} ↔
      ∃ β : Ordinal.{0}, β < ω₁ ∧ isoSetoidOn ℕ φ = bfEquivSetoidOn ℕ φ β :=
  (measurableSet_isoSetoidOn_nat_tfae φ).out 1 3

/-- Restricted isomorphism on `modelsOf (V := ℕ) φ` is Borel if and only if the ambient
non-isomorphic model-pair set is analytic. -/
theorem measurableSet_setOf_isoSetoidOn_nat_iff_analyticSet
    {ι : Type uι} [Countable ι] (φ : L.SentenceInf ι) :
    MeasurableSet {p : modelsOf (V := ℕ) φ × modelsOf (V := ℕ) φ |
        isoSetoidOn ℕ φ p.1 p.2} ↔
      AnalyticSet {p : RelationalConfiguration L ℕ × RelationalConfiguration L ℕ |
        p.1 ∈ modelsOf (V := ℕ) φ ∧ p.2 ∈ modelsOf (V := ℕ) φ ∧ ¬ isoSetoid L ℕ p.1 p.2} :=
  (measurableSet_isoSetoidOn_nat_tfae φ).out 1 2

end BorelIsomorphism

/-- Active non-vacuity witness for Borel restricted isomorphism on `ℕ`: over `Language.empty`,
`isoSetoidOn ℕ (⊤ : Language.empty.Sentenceω)` has Borel graph. -/
theorem measurableSet_setOf_isoSetoidOn_empty_top :
    MeasurableSet {p : modelsOf (V := ℕ) (⊤ : Language.empty.Sentenceω) ×
        modelsOf (V := ℕ) (⊤ : Language.empty.Sentenceω) |
      isoSetoidOn ℕ (⊤ : Language.empty.Sentenceω) p.1 p.2} := by
  rw [measurableSet_setOf_isoSetoidOn_nat_iff_exists_eq_bfEquivSetoidOn]
  refine ⟨0, Ordinal.omega_pos 1, Setoid.ext fun c d ↦ ?_⟩
  refine ⟨fun h ↦ isoSetoidOn_le_bfEquivSetoidOn _ 0 h, fun _ ↦ isoSetoidOn_apply.mpr ?_⟩
  exact isoSetoid_apply.mpr
    ((@Language.empty.nonempty_equiv_iff ℕ ℕ c.1.toStructure d.1.toStructure).mpr rfl)

end TauCeti.RelationalConfiguration

namespace TauCeti

open RelationalConfiguration

section BorelVaught

variable {L : Language.{u, v}} [L.IsRelational] [∀ n, Countable (L.Relations n)]
variable {ι : Type uι} [Countable ι]

/-- **Unconditional Vaught dichotomy from Borel isomorphism on `ℕ`-models.** Whenever restricted
isomorphism on `modelsOf (V := ℕ) φ` has Borel graph, `φ` satisfies Vaught's witnessed perfect-set
dichotomy across all countable models (`HasVaughtDichotomy φ`), without CH. -/
theorem hasVaughtDichotomy_of_measurableSet_isoSetoidOn {φ : L.SentenceInf ι}
    (h : MeasurableSet {p : modelsOf (V := ℕ) φ × modelsOf (V := ℕ) φ |
      isoSetoidOn ℕ φ p.1 p.2}) :
    HasVaughtDichotomy φ := by
  obtain ⟨β, hβ, heq⟩ :=
    (measurableSet_setOf_isoSetoidOn_nat_iff_exists_eq_bfEquivSetoidOn φ).mp h
  apply hasVaughtDichotomy_of_nat
  rw [heq]
  exact countable_quotient_bfEquivSetoidOn_or_hasPerfectAntichainOn ℕ φ hβ

/-- **Unconditional Vaught cardinal count from Borel isomorphism on `ℕ`-models.** Whenever
restricted isomorphism on `modelsOf (V := ℕ) φ` has Borel graph, `φ` has either at most `ℵ₀` or
exactly `𝔠` countable models up to isomorphism (`HasVaughtCount φ`), without CH. -/
theorem hasVaughtCount_of_measurableSet_isoSetoidOn {φ : L.SentenceInf ι}
    (h : MeasurableSet {p : modelsOf (V := ℕ) φ × modelsOf (V := ℕ) φ |
      isoSetoidOn ℕ φ p.1 p.2}) :
    HasVaughtCount φ :=
  (hasVaughtDichotomy_of_measurableSet_isoSetoidOn h).cardinal

end BorelVaught

/-! ### Section 3: Splitting characterizations and coherent large branches for concentration -/

section ConcentrationCharacterizations

variable {L : Language.{u, v}} [L.IsRelational] [Countable (Σ n, L.Relations n)]

/-- **Four-way splitting characterization of level concentration (`List.TFAE`).** Over a relational
language with countably many relation symbols in total, for any thin sentence `φ : L.Sentenceω`
(`IsThinOnNatModels φ`), the following are equivalent for `K = modelsOf (V := ℕ) φ`:
1. `ConcentratedAtBFLevels K`;
2. every subset `B` closed under isomorphism within `K` such that `K ∩ B` and `K \ B` are analytic
   splits `K` so that `K ∩ B` or `K \ B` meets only countably many isomorphism classes;
3. every isomorphism-invariant Borel subset `B` splits `K` so that `K ∩ B` or `K \ B` meets only
   countably many isomorphism classes;
4. for every sentence `θ : L.Sentenceω`, either `Quotient (isoSetoidOn ℕ (φ ⊓ θ))` or
   `Quotient (isoSetoidOn ℕ (φ ⊓ θ.not))` is countable. -/
theorem concentratedAtBFLevels_modelsOf_tfae {φ : L.Sentenceω} (hthin : IsThinOnNatModels φ) :
    List.TFAE
      [ConcentratedAtBFLevels (modelsOf (V := ℕ) φ),
        ∀ B : Set (RelationalConfiguration L ℕ),
          (∀ c ∈ modelsOf (V := ℕ) φ, ∀ d ∈ modelsOf (V := ℕ) φ,
            isoSetoid L ℕ c d → c ∈ B → d ∈ B) →
          AnalyticSet (modelsOf (V := ℕ) φ ∩ B) →
          AnalyticSet (modelsOf (V := ℕ) φ \ B) →
          Countable (Quotient ((isoSetoid L ℕ).comap
              (Subtype.val : ↥(modelsOf (V := ℕ) φ ∩ B) → _))) ∨
            Countable (Quotient ((isoSetoid L ℕ).comap
              (Subtype.val : ↥(modelsOf (V := ℕ) φ \ B) → _))),
        ∀ B : Set (RelationalConfiguration L ℕ),
          IsomorphismInvariant B → MeasurableSet B →
          Countable (Quotient ((isoSetoid L ℕ).comap
              (Subtype.val : ↥(modelsOf (V := ℕ) φ ∩ B) → _))) ∨
            Countable (Quotient ((isoSetoid L ℕ).comap
              (Subtype.val : ↥(modelsOf (V := ℕ) φ \ B) → _))),
        ∀ θ : L.Sentenceω,
          Countable (Quotient (isoSetoidOn ℕ (φ ⊓ θ))) ∨
            Countable (Quotient (isoSetoidOn ℕ (φ ⊓ θ.not)))] := by
  tfae_have 1 → 2 := fun hconc B hinv hCB hCdiff ↦
    hconc.countable_isoClasses_inter_or_sdiff_of_analyticSet hCB hCdiff hinv
  tfae_have 2 → 3 := fun h B hinv hB ↦
    have hK := (measurableSet_modelsOf (V := ℕ) φ).analyticSet
    h B (fun _ _ _ _ hcd hc ↦ (hinv.mem_iff hcd).mp hc) (hK.inter_measurableSet hB)
      (Set.sdiff_eq (modelsOf (V := ℕ) φ) B ▸ hK.inter_measurableSet hB.compl)
  tfae_have 3 → 4 := by
    intro h θ
    have hθinv : IsomorphismInvariant (modelsOf (V := ℕ) θ) :=
      isomorphismInvariant_iff.mpr fun _ _ hcd hc ↦ by
        obtain ⟨e⟩ := isoSetoid_apply.mp hcd
        exact (e.mem_modelsOf_iff θ).mp hc
    have hres := h (modelsOf (V := ℕ) θ) hθinv (measurableSet_modelsOf θ)
    simp only [Setoid.countable_quotient_comap_val_iff] at hres ⊢
    simpa only [modelsOf_inf, modelsOf_not, Set.sdiff_eq] using hres
  tfae_have 4 → 1 := by
    intro h
    refine concentratedAtBFLevels_of_bfScattered_of_sentence_splits hthin.bfScattered_modelsOf
      fun θ ↦ ?_
    have hθ := h θ
    simp only [Setoid.countable_quotient_comap_val_iff] at hθ
    simpa only [modelsOf_inf, modelsOf_not, Set.sdiff_eq] using hθ
  tfae_finish

/-- Borel-split characterization of `ConcentratedAtBFLevels (modelsOf (V := ℕ) φ)` for a thin
sentence `φ : L.Sentenceω`. -/
theorem concentratedAtBFLevels_modelsOf_iff_forall_borel_split
    {φ : L.Sentenceω} (hthin : IsThinOnNatModels φ) :
    ConcentratedAtBFLevels (modelsOf (V := ℕ) φ) ↔
      ∀ B : Set (RelationalConfiguration L ℕ),
        IsomorphismInvariant B → MeasurableSet B →
        Countable (Quotient ((isoSetoid L ℕ).comap
            (Subtype.val : ↥(modelsOf (V := ℕ) φ ∩ B) → _))) ∨
          Countable (Quotient ((isoSetoid L ℕ).comap
            (Subtype.val : ↥(modelsOf (V := ℕ) φ \ B) → _))) :=
  (concentratedAtBFLevels_modelsOf_tfae hthin).out 1 3

/-- **Syntactic sentence-split characterization of concentration.** Over a countable relational
language, a thin sentence `φ : L.Sentenceω` has concentrated `ℕ`-models if and only if every
sentence `θ : L.Sentenceω` yields countably many `ℕ`-models up to isomorphism for `φ ⊓ θ` or for
`φ ⊓ θ.not`. -/
theorem concentratedAtBFLevels_modelsOf_iff_forall_sentence_split
    {φ : L.Sentenceω} (hthin : IsThinOnNatModels φ) :
    ConcentratedAtBFLevels (modelsOf (V := ℕ) φ) ↔
      ∀ θ : L.Sentenceω,
        Countable (Quotient (isoSetoidOn ℕ (φ ⊓ θ))) ∨
          Countable (Quotient (isoSetoidOn ℕ (φ ⊓ θ.not))) :=
  (concentratedAtBFLevels_modelsOf_tfae hthin).out 1 4

/-! #### Coherent unique `ℵ₁`-large branches across countable back-and-forth levels -/

private def bfClassSubtypeEquiv {φ : L.Sentenceω} {α : Ordinal.{0}} (c : modelsOf (V := ℕ) φ) :
    {d : modelsOf (V := ℕ) φ | (⟦d⟧ : Quotient (bfEquivSetoidOn ℕ φ α)) = ⟦c⟧} ≃
      ↥(modelsOf (V := ℕ) φ ∩ {d | bfEquivSetoid L ℕ α c.1 d}) where
  toFun x := ⟨x.1.1, x.1.2,
    (bfEquivSetoid L ℕ α).symm
      (bfEquivSetoidOn_apply.mp (Quotient.exact (s := bfEquivSetoidOn ℕ φ α) x.2))⟩
  invFun y := ⟨⟨y.1, y.2.1⟩,
    Quotient.sound (bfEquivSetoidOn_apply.mpr ((bfEquivSetoid L ℕ α).symm y.2.2))⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def bfClassQuotientEquiv {φ : L.Sentenceω} {α : Ordinal.{0}} (c : modelsOf (V := ℕ) φ) :
    Quotient ((isoSetoidOn ℕ φ).comap
      (Subtype.val : {d : modelsOf (V := ℕ) φ |
        (⟦d⟧ : Quotient (bfEquivSetoidOn ℕ φ α)) = ⟦c⟧} → _)) ≃
      Quotient ((isoSetoid L ℕ).comap
        (Subtype.val : ↥(modelsOf (V := ℕ) φ ∩ {d | bfEquivSetoid L ℕ α c.1 d}) → _)) :=
  Quotient.congr (bfClassSubtypeEquiv c) fun _ _ ↦ isoSetoidOn_apply

private def bfClassComplSubtypeEquiv {φ : L.Sentenceω} {α : Ordinal.{0}}
    (c : modelsOf (V := ℕ) φ) :
    {d : modelsOf (V := ℕ) φ | (⟦d⟧ : Quotient (bfEquivSetoidOn ℕ φ α)) ≠ ⟦c⟧} ≃
      ↥(modelsOf (V := ℕ) φ \ {d | bfEquivSetoid L ℕ α c.1 d}) where
  toFun x := ⟨x.1.1, x.1.2, fun h ↦
    x.2 (Quotient.sound (bfEquivSetoidOn_apply.mpr ((bfEquivSetoid L ℕ α).symm h)))⟩
  invFun y := ⟨⟨y.1, y.2.1⟩, fun h ↦
    y.2.2 ((bfEquivSetoid L ℕ α).symm
      (bfEquivSetoidOn_apply.mp (Quotient.exact (s := bfEquivSetoidOn ℕ φ α) h)))⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def bfClassComplQuotientEquiv {φ : L.Sentenceω} {α : Ordinal.{0}}
    (c : modelsOf (V := ℕ) φ) :
    Quotient ((isoSetoidOn ℕ φ).comap
      (Subtype.val : {d : modelsOf (V := ℕ) φ |
        (⟦d⟧ : Quotient (bfEquivSetoidOn ℕ φ α)) ≠ ⟦c⟧} → _)) ≃
      Quotient ((isoSetoid L ℕ).comap
        (Subtype.val : ↥(modelsOf (V := ℕ) φ \ {d | bfEquivSetoid L ℕ α c.1 d}) → _)) :=
  Quotient.congr (bfClassComplSubtypeEquiv c) fun _ _ ↦ isoSetoidOn_apply

/-- For any thin sentence `φ : L.Sentenceω`, every depth-`α` back-and-forth class `Q` whose
preimage in `modelsOf (V := ℕ) φ` meets uncountably many isomorphism classes meets exactly `ℵ₁`
isomorphism classes. -/
theorem IsThinOnNatModels.mk_quotient_bfEquivClass_eq_aleph_one {φ : L.Sentenceω}
    (hthin : IsThinOnNatModels φ) {α : Ordinal.{0}} (Q : Quotient (bfEquivSetoidOn ℕ φ α))
    (hQ : ¬ Countable (Quotient ((isoSetoidOn ℕ φ).comap
      (Subtype.val : {c : modelsOf (V := ℕ) φ |
        (⟦c⟧ : Quotient (bfEquivSetoidOn ℕ φ α)) = Q} → _)))) :
    #(Quotient ((isoSetoidOn ℕ φ).comap
      (Subtype.val : {c : modelsOf (V := ℕ) φ |
        (⟦c⟧ : Quotient (bfEquivSetoidOn ℕ φ α)) = Q} → _))) = ℵ₁ := by
  induction Q using Quotient.inductionOn with
  | h c =>
    have hscat_sub : BFScattered (modelsOf (V := ℕ) φ ∩ {d | bfEquivSetoid L ℕ α c.1 d}) :=
      hthin.bfScattered_modelsOf.mono inter_subset_left
    have hnot : ¬ Countable (Quotient ((isoSetoid L ℕ).comap
        (Subtype.val : ↥(modelsOf (V := ℕ) φ ∩ {d | bfEquivSetoid L ℕ α c.1 d}) → _))) := by
      rwa [← (bfClassQuotientEquiv c).countable_iff]
    have : Uncountable (Quotient ((isoSetoid L ℕ).comap
        (Subtype.val : ↥(modelsOf (V := ℕ) φ ∩ {d | bfEquivSetoid L ℕ α c.1 d}) → _))) :=
      not_countable_iff.mp hnot
    rw [Cardinal.mk_congr (bfClassQuotientEquiv c)]
    exact (isIsolatingRank_scottHeight L).mk_isoClasses_eq_aleph_one hscat_sub

/-- On a concentrated model class `modelsOf (V := ℕ) φ`, at any countable level `α < ω₁`, the
complement `{c | ⟦c⟧ ≠ Q}` of any uncountable depth-`α` class `Q` meets only countably many
isomorphism classes. -/
theorem ConcentratedAtBFLevels.countable_quotient_bfEquivClass_ne {φ : L.Sentenceω}
    (hconc : ConcentratedAtBFLevels (modelsOf (V := ℕ) φ))
    {α : Ordinal.{0}} (hα : α < ω₁) {Q : Quotient (bfEquivSetoidOn ℕ φ α)}
    (hQ : ¬ Countable (Quotient ((isoSetoidOn ℕ φ).comap
      (Subtype.val : {c : modelsOf (V := ℕ) φ |
        (⟦c⟧ : Quotient (bfEquivSetoidOn ℕ φ α)) = Q} → _)))) :
    Countable (Quotient ((isoSetoidOn ℕ φ).comap
      (Subtype.val : {c : modelsOf (V := ℕ) φ |
        (⟦c⟧ : Quotient (bfEquivSetoidOn ℕ φ α)) ≠ Q} → _))) := by
  induction Q using Quotient.inductionOn with
  | h c =>
    rw [(bfClassComplQuotientEquiv c).countable_iff]
    have hsplit := hconc.countable_isoClasses_inter_modelsOf_or_sdiff
      (measurableSet_modelsOf φ).analyticSet (c.1.scottSentenceAtLevel α)
    rw [modelsOf_scottSentenceAtLevel c.1 hα] at hsplit
    refine hsplit.resolve_left ?_
    rwa [← (bfClassQuotientEquiv c).countable_iff]

/-- **Existence and uniqueness of the uncountable depth-`α` class.** If `modelsOf (V := ℕ) φ` is
concentrated at countable back-and-forth levels and has uncountably many isomorphism classes, then
at every countable ordinal `α < ω₁` there is a unique depth-`α` equivalence class `Q` whose
preimage in `modelsOf (V := ℕ) φ` meets uncountably many isomorphism classes. -/
theorem ConcentratedAtBFLevels.existsUnique_uncountable_bfEquivSetoidOn {φ : L.Sentenceω}
    (hconc : ConcentratedAtBFLevels (modelsOf (V := ℕ) φ))
    [Uncountable (Quotient (isoSetoidOn ℕ φ))] {α : Ordinal.{0}} (hα : α < ω₁) :
    ∃! Q : Quotient (bfEquivSetoidOn ℕ φ α),
      ¬ Countable (Quotient ((isoSetoidOn ℕ φ).comap
        (Subtype.val : {c : modelsOf (V := ℕ) φ |
          (⟦c⟧ : Quotient (bfEquivSetoidOn ℕ φ α)) = Q} → _))) := by
  have : Countable (Quotient (bfEquivSetoidOn ℕ φ α)) := hconc.bfScattered.countable_quotient hα
  have hK_not_count : ¬ (Quotient.mk (isoSetoid L ℕ) '' modelsOf (V := ℕ) φ).Countable := by
    rw [← Setoid.countable_quotient_comap_val_iff]
    exact not_countable_iff.mpr (inferInstance : Uncountable (Quotient (isoSetoidOn ℕ φ)))
  have hsplit : ∀ θ : L.Sentenceω,
      (Quotient.mk (isoSetoid L ℕ) '' (modelsOf (V := ℕ) φ ∩ modelsOf θ)).Countable ∨
        (Quotient.mk (isoSetoid L ℕ) '' (modelsOf (V := ℕ) φ \ modelsOf θ)).Countable := by
    intro θ
    have hθ := hconc.countable_quotient_isoSetoidOn_inf_or_inf_not θ
    simp only [Setoid.countable_quotient_comap_val_iff] at hθ
    simpa only [modelsOf_inf, modelsOf_not, Set.sdiff_eq] using hθ
  obtain ⟨c₀, hc₀, hbig, hsmall⟩ :=
    exists_bfClass_uncountable_isoClasses_and_countable_sdiff hK_not_count hsplit hα
  let x₀ : modelsOf (V := ℕ) φ := ⟨c₀, hc₀⟩
  refine ⟨⟦x₀⟧, fun hc ↦ hbig ?_, fun Q hQ ↦ ?_⟩
  · rwa [← Setoid.countable_quotient_comap_val_iff, ← (bfClassQuotientEquiv x₀).countable_iff]
  · induction Q using Quotient.inductionOn with
    | h c =>
      by_contra hne
      apply hQ
      rw [(bfClassQuotientEquiv c).countable_iff, Setoid.countable_quotient_comap_val_iff]
      have hsub : modelsOf (V := ℕ) φ ∩ {d | bfEquivSetoid L ℕ α c.1 d} ⊆
          modelsOf (V := ℕ) φ \ {d | bfEquivSetoid L ℕ α c₀ d} :=
        fun d hd ↦ ⟨hd.1, fun hc₀d ↦ hne <| Quotient.sound <| bfEquivSetoidOn_apply.mpr <|
          (bfEquivSetoid L ℕ α).trans hd.2 ((bfEquivSetoid L ℕ α).symm hc₀d)⟩
      exact hsmall.mono (image_mono hsub)

/-- **The canonical `ℵ₁`-large depth-`α` class** of an uncountable concentrated sentence
`φ : L.Sentenceω` at countable ordinal depth `α < ω₁`. -/
noncomputable def ConcentratedAtBFLevels.largeBFClass {φ : L.Sentenceω}
    (hconc : ConcentratedAtBFLevels (modelsOf (V := ℕ) φ))
    [Uncountable (Quotient (isoSetoidOn ℕ φ))] {α : Ordinal.{0}} (hα : α < ω₁) :
    Quotient (bfEquivSetoidOn ℕ φ α) :=
  (hconc.existsUnique_uncountable_bfEquivSetoidOn hα).choose

/-- Unfolding identity for `ConcentratedAtBFLevels.largeBFClass`. -/
theorem ConcentratedAtBFLevels.largeBFClass_def {φ : L.Sentenceω}
    (hconc : ConcentratedAtBFLevels (modelsOf (V := ℕ) φ))
    [Uncountable (Quotient (isoSetoidOn ℕ φ))] {α : Ordinal.{0}} (hα : α < ω₁) :
    hconc.largeBFClass hα = (hconc.existsUnique_uncountable_bfEquivSetoidOn hα).choose :=
  (rfl)

/-- The preimage of `hconc.largeBFClass hα` in `modelsOf (V := ℕ) φ` meets uncountably many
isomorphism classes. -/
theorem ConcentratedAtBFLevels.not_countable_quotient_largeBFClass {φ : L.Sentenceω}
    (hconc : ConcentratedAtBFLevels (modelsOf (V := ℕ) φ))
    [Uncountable (Quotient (isoSetoidOn ℕ φ))] {α : Ordinal.{0}} (hα : α < ω₁) :
    ¬ Countable (Quotient ((isoSetoidOn ℕ φ).comap
      (Subtype.val : {c : modelsOf (V := ℕ) φ |
        (⟦c⟧ : Quotient (bfEquivSetoidOn ℕ φ α)) = hconc.largeBFClass hα} → _))) :=
  (hconc.existsUnique_uncountable_bfEquivSetoidOn hα).choose_spec.1

/-- Uniqueness characterization of `hconc.largeBFClass hα`: a depth-`α` class equals
`hconc.largeBFClass hα` if and only if its preimage in `modelsOf (V := ℕ) φ` meets uncountably many
isomorphism classes. -/
theorem ConcentratedAtBFLevels.eq_largeBFClass_iff {φ : L.Sentenceω}
    (hconc : ConcentratedAtBFLevels (modelsOf (V := ℕ) φ))
    [Uncountable (Quotient (isoSetoidOn ℕ φ))] {α : Ordinal.{0}} (hα : α < ω₁)
    {Q : Quotient (bfEquivSetoidOn ℕ φ α)} :
    Q = hconc.largeBFClass hα ↔
      ¬ Countable (Quotient ((isoSetoidOn ℕ φ).comap
        (Subtype.val : {c : modelsOf (V := ℕ) φ |
          (⟦c⟧ : Quotient (bfEquivSetoidOn ℕ φ α)) = Q} → _))) :=
  ⟨fun h ↦ h ▸ hconc.not_countable_quotient_largeBFClass hα,
    (hconc.existsUnique_uncountable_bfEquivSetoidOn hα).choose_spec.2 Q⟩

/-- The complement `{c | ⟦c⟧ ≠ hconc.largeBFClass hα}` in `modelsOf (V := ℕ) φ` meets only
countably many isomorphism classes. -/
theorem ConcentratedAtBFLevels.countable_quotient_ne_largeBFClass {φ : L.Sentenceω}
    (hconc : ConcentratedAtBFLevels (modelsOf (V := ℕ) φ))
    [Uncountable (Quotient (isoSetoidOn ℕ φ))] {α : Ordinal.{0}} (hα : α < ω₁) :
    Countable (Quotient ((isoSetoidOn ℕ φ).comap
      (Subtype.val : {c : modelsOf (V := ℕ) φ |
        (⟦c⟧ : Quotient (bfEquivSetoidOn ℕ φ α)) ≠ hconc.largeBFClass hα} → _))) :=
  hconc.countable_quotient_bfEquivClass_ne hα (hconc.not_countable_quotient_largeBFClass hα)

/-- The preimage of `hconc.largeBFClass hα` in `modelsOf (V := ℕ) φ` meets exactly `ℵ₁`
isomorphism classes. -/
theorem ConcentratedAtBFLevels.mk_quotient_largeBFClass_eq_aleph_one {φ : L.Sentenceω}
    (hconc : ConcentratedAtBFLevels (modelsOf (V := ℕ) φ))
    [Uncountable (Quotient (isoSetoidOn ℕ φ))] {α : Ordinal.{0}} (hα : α < ω₁) :
    #(Quotient ((isoSetoidOn ℕ φ).comap
      (Subtype.val : {c : modelsOf (V := ℕ) φ |
        (⟦c⟧ : Quotient (bfEquivSetoidOn ℕ φ α)) = hconc.largeBFClass hα} → _))) = ℵ₁ := by
  have hthin : IsThinOnNatModels φ :=
    bfScattered_modelsOf_iff_isThinOnNatModels.mp hconc.bfScattered
  exact hthin.mk_quotient_bfEquivClass_eq_aleph_one (hconc.largeBFClass hα)
    (hconc.not_countable_quotient_largeBFClass hα)

/-- **Coherence of uncountable back-and-forth classes across levels `α ≤ β < ω₁`.** On a
concentrated model class `modelsOf (V := ℕ) φ`, if `Qα` and `Qβ` are uncountable classes at levels
`α ≤ β` with `α < ω₁`, then every representative `c : modelsOf (V := ℕ) φ` of `Qβ` represents
`Qα`. -/
theorem ConcentratedAtBFLevels.mk_eq_of_le_of_not_countable {φ : L.Sentenceω}
    (hconc : ConcentratedAtBFLevels (modelsOf (V := ℕ) φ))
    {α β : Ordinal.{0}} (hαβ : α ≤ β) (hα : α < ω₁)
    {Qα : Quotient (bfEquivSetoidOn ℕ φ α)}
    (hQα : ¬ Countable (Quotient ((isoSetoidOn ℕ φ).comap
      (Subtype.val : {d : modelsOf (V := ℕ) φ |
        (⟦d⟧ : Quotient (bfEquivSetoidOn ℕ φ α)) = Qα} → _))))
    {Qβ : Quotient (bfEquivSetoidOn ℕ φ β)}
    (hQβ : ¬ Countable (Quotient ((isoSetoidOn ℕ φ).comap
      (Subtype.val : {d : modelsOf (V := ℕ) φ |
        (⟦d⟧ : Quotient (bfEquivSetoidOn ℕ φ β)) = Qβ} → _))))
    {c : modelsOf (V := ℕ) φ}
    (hc : (⟦c⟧ : Quotient (bfEquivSetoidOn ℕ φ β)) = Qβ) :
    (⟦c⟧ : Quotient (bfEquivSetoidOn ℕ φ α)) = Qα := by
  by_contra hne
  have hcompl := hconc.countable_quotient_bfEquivClass_ne hα hQα
  apply hQβ
  rw [← hc, (bfClassQuotientEquiv c).countable_iff, Setoid.countable_quotient_comap_val_iff]
  induction Qα using Quotient.inductionOn with
  | h a =>
    rw [(bfClassComplQuotientEquiv a).countable_iff, Setoid.countable_quotient_comap_val_iff]
      at hcompl
    have hsub : modelsOf (V := ℕ) φ ∩ {d | bfEquivSetoid L ℕ β c.1 d} ⊆
        modelsOf (V := ℕ) φ \ {d | bfEquivSetoid L ℕ α a.1 d} :=
      fun d hd ↦ ⟨hd.1, fun had ↦ hne <| Quotient.sound <| bfEquivSetoidOn_apply.mpr <|
        (bfEquivSetoid L ℕ α).trans (bfEquivSetoid_anti hαβ hd.2)
          ((bfEquivSetoid L ℕ α).symm had)⟩
    exact hcompl.mono (image_mono hsub)

/-- **Coherence of `largeBFClass` on representatives.** For `α ≤ β < ω₁`, every model
`c : modelsOf (V := ℕ) φ` representing `hconc.largeBFClass hβ` at level `β` also represents
`hconc.largeBFClass (hαβ.trans_lt hβ)` at level `α`. -/
theorem ConcentratedAtBFLevels.mk_eq_largeBFClass_of_le {φ : L.Sentenceω}
    (hconc : ConcentratedAtBFLevels (modelsOf (V := ℕ) φ))
    [Uncountable (Quotient (isoSetoidOn ℕ φ))]
    {α β : Ordinal.{0}} (hαβ : α ≤ β) {hβ : β < ω₁} {c : modelsOf (V := ℕ) φ}
    (hc : (⟦c⟧ : Quotient (bfEquivSetoidOn ℕ φ β)) = hconc.largeBFClass hβ) :
    (⟦c⟧ : Quotient (bfEquivSetoidOn ℕ φ α)) = hconc.largeBFClass (hαβ.trans_lt hβ) :=
  hconc.mk_eq_of_le_of_not_countable hαβ (hαβ.trans_lt hβ)
    (hconc.not_countable_quotient_largeBFClass (hαβ.trans_lt hβ))
    (hconc.not_countable_quotient_largeBFClass hβ) hc

/-- **Quotient-projection coherence of `largeBFClass`.** For `α ≤ β < ω₁`, the canonical quotient
projection `Setoid.map_of_le (bfEquivSetoidOn_anti φ hαβ)` sends `hconc.largeBFClass hβ` to
`hconc.largeBFClass (hαβ.trans_lt hβ)`. -/
@[simp]
theorem ConcentratedAtBFLevels.map_of_le_largeBFClass {φ : L.Sentenceω}
    (hconc : ConcentratedAtBFLevels (modelsOf (V := ℕ) φ))
    [Uncountable (Quotient (isoSetoidOn ℕ φ))]
    {α β : Ordinal.{0}} (hαβ : α ≤ β) (hβ : β < ω₁) :
    Setoid.map_of_le (bfEquivSetoidOn_anti φ hαβ) (hconc.largeBFClass hβ) =
      hconc.largeBFClass (hαβ.trans_lt hβ) := by
  obtain ⟨c, hc⟩ := Quotient.exists_rep (hconc.largeBFClass hβ)
  rw [← hc]
  simpa using hconc.mk_eq_largeBFClass_of_le hαβ hc

end ConcentrationCharacterizations

/-- Positive `[Nontrivial]` concentration witness on `ℕ`: the pure-set model class
`modelsOf (V := ℕ) (⊤ : Language.empty.Sentenceω)` is concentrated at back-and-forth levels. -/
theorem concentratedAtBFLevels_modelsOf_empty_top :
    ConcentratedAtBFLevels (modelsOf (V := ℕ) (⊤ : Language.empty.Sentenceω)) := by
  have h1 : #(Quotient (isoSetoidOn ℕ (⊤ : Language.empty.Sentenceω))) ≤ ℵ₀ := by
    rw [mk_quotient_isoSetoidOn_empty_top]
    exact one_le_aleph0
  have : Countable (Quotient (isoSetoidOn ℕ (⊤ : Language.empty.Sentenceω))) :=
    mk_le_aleph0_iff.mp h1
  exact ConcentratedAtBFLevels.of_countable_isoClasses

/-- Negative `[Nontrivial]` concentration witness on `ℕ`: the equivalence-relation model class
`modelsOf (V := ℕ) equivalenceRelationSentence` is not concentrated at back-and-forth levels. -/
theorem not_concentratedAtBFLevels_modelsOf_equivalenceRelationSentence :
    ¬ ConcentratedAtBFLevels (modelsOf (V := ℕ) equivalenceRelationSentence) := fun hconc ↦
  hconc.bfScattered.not_hasCantorAntichainOn
    hasCantorAntichainOn_modelsOf_equivalenceRelationSentence

end TauCeti
