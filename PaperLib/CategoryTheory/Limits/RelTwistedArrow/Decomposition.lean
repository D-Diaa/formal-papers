module

public import Mathlib.CategoryTheory.Adjunction.Reflective
public import PaperLib.CategoryTheory.Limits.RelTwistedArrow.Fiber
public import PaperLib.CategoryTheory.Limits.ZeroCofinal.Cover

/-!
# Top-Source Coreflection and Inductive Pushout/Pullback Decomposition of `RelTwistedArrow`

This module constructs the top-source coreflective subcategory ${}^0\mathrm{Tw}(I)$
(`PaperLib.CategoryTheory.RelTwistedArrow.TopSourceSubcat`) with terminal object $(\top, \top)$,
defines the covering subcategories $\mathrm{Tw}(I)^{> 1}$ (`CardGtOneSubcat`) and
$\mathrm{Tw}(I)^{\mathrm{pt}}$ (`BotTargetSubcat`) with terminal object $(\bot, \bot)$, proves the
inductive cocartesian decomposition in `Cat` together with the corresponding pushout and pullback
decompositions of colimits and limits, establishes the subsingleton equivalence
$\mathrm{Tw}(I) \simeq \mathrm{Discrete}\,\mathrm{PUnit}$, and provides nontrivial positive and
negative witnesses for object properties of `RelTwistedArrow`, all under standard Lean axioms.

## Main definitions

- `PaperLib.CategoryTheory.RelTwistedArrow.topSourceProp`,
  `PaperLib.CategoryTheory.RelTwistedArrow.TopSourceSubcat`,
  `PaperLib.CategoryTheory.RelTwistedArrow.topSourceIncl`,
  `PaperLib.CategoryTheory.RelTwistedArrow.topSourceRetract`,
  `PaperLib.CategoryTheory.RelTwistedArrow.topSourceAdjunction`,
  `PaperLib.CategoryTheory.RelTwistedArrow.isTerminalTopTop`: coreflection onto ${}^0\mathrm{Tw}(I)$
  and its terminal object $(\top, \top)$.
- `PaperLib.CategoryTheory.RelTwistedArrow.cardGtOneProp`,
  `PaperLib.CategoryTheory.RelTwistedArrow.CardGtOneSubcat`,
  `PaperLib.CategoryTheory.RelTwistedArrow.botTargetProp`,
  `PaperLib.CategoryTheory.RelTwistedArrow.BotTargetSubcat`,
  `PaperLib.CategoryTheory.RelTwistedArrow.isTerminalBotBot`: downward-closed covering subcategories
  $\mathrm{Tw}(I)^{> 1}$ and $\mathrm{Tw}(I)^{\mathrm{pt}}$.
- `PaperLib.CategoryTheory.RelTwistedArrow.equivalencePUnit`: subsingleton equivalence with
  `Discrete PUnit.{1}`.

## Main results

- `PaperLib.CategoryTheory.RelTwistedArrow.instCoreflectiveTopSourceIncl`: `Coreflective`
  instance for the inclusion `topSourceIncl I`.
- `PaperLib.CategoryTheory.RelTwistedArrow.cardGtOneProp_iff_one_lt_card`: cardinality
  characterization of $\mathrm{Tw}(I)^{> 1}$ for nonempty finite $I$.
- `PaperLib.CategoryTheory.RelTwistedArrow.isPushout_cat_inductive`,
  `PaperLib.CategoryTheory.RelTwistedArrow.isPushout_colimit_inductive`,
  `PaperLib.CategoryTheory.RelTwistedArrow.isPullback_limit_inductive`: inductive cocartesian
  decomposition in `Cat` and pushout/pullback decompositions of colimits and limits.

## References

- M. Kashiwara and P. Schapira, *Categories and Sheaves*, Grundlehren der Mathematischen
  Wissenschaften, Springer-Verlag, Berlin, 2006, `doi:10.1007/3-540-27950-4`.
- S. Mac Lane, *Categories for the Working Mathematician*, Graduate Texts in Mathematics **5**,
  Springer-Verlag, New York, 1971, `doi:10.1007/978-1-4612-9839-7`.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.RelTwistedArrow

namespace PaperLib.CategoryTheory.RelTwistedArrow

section RelTwistedArrowDecomposition

universe u

/-- Object property ${}^0\mathrm{Tw}(I) \subseteq \mathrm{Tw}(I)$ of chains with $q_J = \top$. -/
@[expose]
def topSourceProp (I : Type u) : ObjectProperty (RelTwistedArrow I) := fun a ↦ a.src = ⊤

/-- Membership characterization for `PaperLib.CategoryTheory.RelTwistedArrow.topSourceProp`:
`a.src = ⊤`. -/
@[simp, grind =]
lemma topSourceProp_iff (I : Type u) (a : RelTwistedArrow I) :
    topSourceProp I a ↔ a.src = ⊤ := Iff.rfl

/-- Full subcategory ${}^0\mathrm{Tw}(I)$ of chains with $q_J = \top$. -/
abbrev TopSourceSubcat (I : Type u) := (topSourceProp I).FullSubcategory

/-- Canonical inclusion $j : {}^0\mathrm{Tw}(I) \hookrightarrow \mathrm{Tw}(I)$. -/
@[expose]
def topSourceIncl (I : Type u) : TopSourceSubcat I ⥤ RelTwistedArrow I := (topSourceProp I).ι

/-- Object action of `topSourceIncl` sends `a` to its underlying chain `a.obj`. -/
@[simp, grind =]
lemma topSourceIncl_obj (I : Type u) (a : TopSourceSubcat I) :
    (topSourceIncl I).obj a = a.obj := rfl

/-- Morphism action of `topSourceIncl` sends `h` to `h.hom`. -/
@[simp, grind =]
lemma topSourceIncl_map (I : Type u) {a b : TopSourceSubcat I} (h : a ⟶ b) :
    (topSourceIncl I).map h = h.hom := rfl

/-- Right-adjoint retraction $j^R : \mathrm{Tw}(I) \to {}^0\mathrm{Tw}(I)$, $(q_J, q_K) \mapsto
(\top, q_K)$. -/
@[expose, simps]
def topSourceRetract (I : Type u) : RelTwistedArrow I ⥤ TopSourceSubcat I where
  obj a := ⟨⟨⊤, a.tgt, le_top⟩, rfl⟩
  map h := ObjectProperty.homMk (homOfLE ⟨le_rfl, (leOfHom h).2⟩)

/-- Coreflection adjunction `topSourceIncl I ⊣ topSourceRetract I` onto ${}^0\mathrm{Tw}(I)$. -/
def topSourceAdjunction (I : Type u) : topSourceIncl I ⊣ topSourceRetract I :=
  Adjunction.mkOfUnitCounit
    ⟨⟨fun a ↦ ObjectProperty.homMk (homOfLE ⟨a.2.ge, le_rfl⟩),
        fun _ _ _ ↦ Subsingleton.elim _ _⟩,
      ⟨fun _ ↦ homOfLE ⟨le_top, le_rfl⟩, fun _ _ _ ↦ Subsingleton.elim _ _⟩,
      by ext; exact Subsingleton.elim _ _, by ext; exact Subsingleton.elim _ _⟩

/-- Unit component of `topSourceAdjunction` at `a : TopSourceSubcat I`. -/
@[simp, grind =]
lemma topSourceAdjunction_unit_app (I : Type u) (a : TopSourceSubcat I) :
    (topSourceAdjunction I).unit.app a = (ObjectProperty.homMk (homOfLE ⟨a.2.ge, le_rfl⟩) :
      a ⟶ (topSourceRetract I).obj ((topSourceIncl I).obj a)) := rfl

/-- Counit component of `topSourceAdjunction` at `a : RelTwistedArrow I`. -/
@[simp, grind =]
lemma topSourceAdjunction_counit_app (I : Type u) (a : RelTwistedArrow I) :
    (topSourceAdjunction I).counit.app a =
      (homOfLE ⟨le_top, le_rfl⟩ : (topSourceIncl I).obj ((topSourceRetract I).obj a) ⟶ a) := rfl

/-- The full inclusion `topSourceIncl I` exhibits `TopSourceSubcat I` as a coreflective full
subcategory of `RelTwistedArrow I`. -/
instance instCoreflectiveTopSourceIncl (I : Type u) : Coreflective (topSourceIncl I) where
  toFull := inferInstanceAs ((topSourceProp I).ι.Full)
  toFaithful := inferInstanceAs ((topSourceProp I).ι.Faithful)
  R := topSourceRetract I
  adj := topSourceAdjunction I

/-- The object $(\top, \top)$ is terminal in ${}^0\mathrm{Tw}(I)$. -/
def isTerminalTopTop (I : Type u) : IsTerminal (⟨topTop I, rfl⟩ : TopSourceSubcat I) :=
  IsTerminal.ofUniqueHom (fun a ↦ ObjectProperty.homMk (homOfLE ⟨a.2.ge, le_top⟩))
    (fun _ _ ↦ Subsingleton.elim _ _)

/-- Unique morphism from `a : TopSourceSubcat I` to the terminal object `⟨topTop I, rfl⟩`. -/
@[simp, grind =]
lemma isTerminalTopTop_from (I : Type u) (a : TopSourceSubcat I) :
    (isTerminalTopTop I).from a = (ObjectProperty.homMk (homOfLE ⟨a.2.ge, le_top⟩) :
      a ⟶ (⟨topTop I, rfl⟩ : TopSourceSubcat I)) := Subsingleton.elim _ _

/-- Object property $\mathrm{Tw}(I)^{> 1} \subseteq \mathrm{Tw}(I)$ of chains with $q_J \ne \bot$.
-/
@[expose]
def cardGtOneProp (I : Type u) : ObjectProperty (RelTwistedArrow I) := fun a ↦ a.src ≠ ⊥

/-- Membership characterization for `cardGtOneProp`: `a.src ≠ ⊥`. -/
@[simp, grind =]
lemma cardGtOneProp_iff (I : Type u) (a : RelTwistedArrow I) :
    cardGtOneProp I a ↔ a.src ≠ ⊥ := Iff.rfl

/-- For nonempty finite $I$, `cardGtOneProp I a` holds iff $1 < a.\mathrm{src}.\mathrm{card}$. -/
theorem cardGtOneProp_iff_one_lt_card {I : Type u} [Nonempty I] [Finite I]
    (a : RelTwistedArrow I) : cardGtOneProp I a ↔ 1 < a.src.card := by
  rw [cardGtOneProp_iff]
  refine ⟨fun hne ↦ ?_, fun hlt hbot ↦ by rw [hbot, SurjectionQuotient.card_bot] at hlt; omega⟩
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt a.src.card_pos) with hgt1 | heq1
  · exact hgt1
  · exfalso; apply hne; apply SurjectionQuotient.ext; ext i₁ i₂
    simp only [SurjectionQuotient.toSetoid_bot_rel, iff_true]; rw [← a.src.proj_eq_iff]
    have hcard1 : Nat.card a.src.Carrier = 1 := SurjectionQuotient.card_def a.src ▸ heq1.symm
    have : Subsingleton a.src.Carrier := (Nat.card_eq_one_iff_unique.mp hcard1).1
    exact Subsingleton.elim _ _

/-- Full subcategory $\mathrm{Tw}(I)^{> 1}$ of chains with $q_J \ne \bot$. -/
abbrev CardGtOneSubcat (I : Type u) := (cardGtOneProp I).FullSubcategory

/-- Object property $\mathrm{Tw}(I)^{\mathrm{pt}} \subseteq \mathrm{Tw}(I)$ of chains with $q_K =
\bot$. -/
@[expose]
def botTargetProp (I : Type u) : ObjectProperty (RelTwistedArrow I) := fun a ↦ a.tgt = ⊥

/-- Membership characterization for `botTargetProp`: `a.tgt = ⊥`. -/
@[simp, grind =]
lemma botTargetProp_iff (I : Type u) (a : RelTwistedArrow I) :
    botTargetProp I a ↔ a.tgt = ⊥ := Iff.rfl

/-- Full subcategory $\mathrm{Tw}(I)^{\mathrm{pt}}$ of chains with $q_K = \bot$. -/
abbrev BotTargetSubcat (I : Type u) := (botTargetProp I).FullSubcategory

private lemma cardGtOneProp_or_botTargetProp {I : Type u} (a : RelTwistedArrow I) :
    cardGtOneProp I a ∨ botTargetProp I a :=
  (em (a.src = ⊥)).elim (fun h ↦ Or.inr (le_bot_iff.mp (a.tgt_le_src.trans h.le))) Or.inl

private lemma cardGtOneProp_downward {I : Type u} {a b : RelTwistedArrow I}
    (f : a ⟶ b) (hb : cardGtOneProp I b) : cardGtOneProp I a :=
  fun ha ↦ hb (le_bot_iff.mp ((leOfHom f).1.trans ha.le))

private lemma botTargetProp_downward {I : Type u} {a b : RelTwistedArrow I}
    (f : a ⟶ b) (hb : botTargetProp I b) : botTargetProp I a :=
  le_bot_iff.mp ((leOfHom f).2.trans hb.le)

/-- Terminal object $(\bot, \bot)$ of `BotTargetSubcat I`. -/
def isTerminalBotBot (I : Type u) : IsTerminal (⟨botBot I, rfl⟩ : BotTargetSubcat I) :=
  IsTerminal.ofUniqueHom (fun a ↦ ObjectProperty.homMk (homOfLE ⟨bot_le, a.2.le⟩))
    (fun _ _ ↦ Subsingleton.elim _ _)

/-- Unique morphism from `a : BotTargetSubcat I` to the terminal object `⟨botBot I, rfl⟩`. -/
@[simp, grind =]
lemma isTerminalBotBot_from (I : Type u) (a : BotTargetSubcat I) :
    (isTerminalBotBot I).from a = (ObjectProperty.homMk (homOfLE ⟨bot_le, a.2.le⟩) :
      a ⟶ (⟨botBot I, rfl⟩ : BotTargetSubcat I)) := Subsingleton.elim _ _

/-- Cocartesian square in `Cat` decomposing $\mathrm{Tw}(I)$ along $\mathrm{Tw}(I)^{> 1}$ and
$\mathrm{Tw}(I)^{\mathrm{pt}}$. -/
theorem isPushout_cat_inductive (I : Type u) :
    IsPushout
      (ObjectProperty.ιOfLE
        (inf_le_left : cardGtOneProp I ⊓ botTargetProp I ≤ cardGtOneProp I)).toCatHom
      (ObjectProperty.ιOfLE
        (inf_le_right : cardGtOneProp I ⊓ botTargetProp I ≤ botTargetProp I)).toCatHom
      (cardGtOneProp I).ι.toCatHom (botTargetProp I).ι.toCatHom :=
  ObjectProperty.isPushout_cat_of_cover (cardGtOneProp I) (botTargetProp I)
    cardGtOneProp_or_botTargetProp (fun _ _ f hb ↦ cardGtOneProp_downward f hb)
    (fun _ _ f hb ↦ botTargetProp_downward f hb)

/-- Pushout square decomposing $\mathrm{colim}_{\mathrm{Tw}(I)}\, h$ along $\mathrm{Tw}(I)^{> 1}$
and $\mathrm{Tw}(I)^{\mathrm{pt}}$. -/
theorem isPushout_colimit_inductive {I : Type u} {E : Type*} [Category* E]
    (h : RelTwistedArrow I ⥤ E)
    [HasColimit ((cardGtOneProp I ⊓ botTargetProp I).ι ⋙ h)]
    [HasColimit ((cardGtOneProp I).ι ⋙ h)]
    [HasColimit ((botTargetProp I).ι ⋙ h)] [HasColimit h] :
    IsPushout
      (ObjectProperty.colimitPreInfLeft (cardGtOneProp I) (botTargetProp I) h)
      (ObjectProperty.colimitPreInfRight (cardGtOneProp I) (botTargetProp I) h)
      (colimit.pre h (cardGtOneProp I).ι) (colimit.pre h (botTargetProp I).ι) :=
  ObjectProperty.isPushout_colimit_of_cover (cardGtOneProp I) (botTargetProp I)
    cardGtOneProp_or_botTargetProp (fun _ _ f hb ↦ cardGtOneProp_downward f hb)
    (fun _ _ f hb ↦ botTargetProp_downward f hb) h

/-- Pullback square decomposing $\lim_{\mathrm{Tw}(I)^{\mathrm{op}}}\, h$ along
$(\mathrm{Tw}(I)^{> 1})^{\mathrm{op}}$ and $(\mathrm{Tw}(I)^{\mathrm{pt}})^{\mathrm{op}}$. -/
theorem isPullback_limit_inductive {I : Type u} {E : Type*} [Category* E]
    (h : (RelTwistedArrow I)ᵒᵖ ⥤ E)
    [HasLimit ((cardGtOneProp I ⊓ botTargetProp I).ι.op ⋙ h)]
    [HasLimit ((cardGtOneProp I).ι.op ⋙ h)]
    [HasLimit ((botTargetProp I).ι.op ⋙ h)] [HasLimit h] :
    IsPullback
      (limit.pre h (cardGtOneProp I).ι.op) (limit.pre h (botTargetProp I).ι.op)
      (ObjectProperty.limitPreInfLeft (cardGtOneProp I) (botTargetProp I) h)
      (ObjectProperty.limitPreInfRight (cardGtOneProp I) (botTargetProp I) h) :=
  ObjectProperty.isPullback_limit_of_cover (cardGtOneProp I) (botTargetProp I)
    cardGtOneProp_or_botTargetProp (fun _ _ f hb ↦ cardGtOneProp_downward f hb)
    (fun _ _ f hb ↦ botTargetProp_downward f hb) h

/-- When `Subsingleton I`, `RelTwistedArrow I` is equivalent to `Discrete PUnit.{1}`. -/
@[expose, simps!]
def equivalencePUnit (I : Type u) [Subsingleton I] :
    RelTwistedArrow I ≌ Discrete PUnit.{1} where
  functor := (Functor.const _).obj ⟨PUnit.unit⟩
  inverse := (Functor.const _).obj (topTop I)
  unitIso := NatIso.ofComponents
    (fun _ ↦ eqToIso (by
      have hsub : Subsingleton (SurjectionQuotient I) :=
        ⟨fun q₁ q₂ ↦ SurjectionQuotient.ext (Setoid.ext fun i₁ i₂ ↦ by
          rw [Subsingleton.elim i₁ i₂]
          exact ⟨fun _ ↦ q₂.toSetoid.refl' _, fun _ ↦ q₁.toSetoid.refl' _⟩)⟩
      apply RelTwistedArrow.ext <;> exact @Subsingleton.elim (SurjectionQuotient I) hsub _ _))
    (fun _ ↦ Subsingleton.elim _ _)
  counitIso := Iso.refl _

section Witnesses

variable (I : Type u) [Nontrivial I]

private lemma exists_not_injective_self : ∃ f : I → I, ¬ Function.Injective f := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne I
  exact ⟨Function.const I x, fun hinj ↦ hxy (hinj rfl)⟩

/-- Positive nontrivial witness for `targetProp` on any nontrivial type $I$. -/
theorem exists_targetProp :
    ∃ f : I → I, ¬ Function.Injective f ∧ ∃ a : RelTwistedArrow I, targetProp f a := by
  obtain ⟨f, hf⟩ := exists_not_injective_self I
  exact ⟨f, hf, botBot I, bot_le⟩

/-- Negative nontrivial witness for `targetProp` on any nontrivial type $I$. -/
theorem exists_not_targetProp :
    ∃ f : I → I, ¬ Function.Injective f ∧ ∃ a : RelTwistedArrow I, ¬ targetProp f a := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne I
  refine ⟨Function.const I x, fun hinj ↦ hxy (hinj rfl), topTop I, ?_⟩
  rw [targetProp_iff, topTop_tgt, SurjectionQuotient.ofMap_const, top_le_iff]
  exact (bot_ne_top : (⊥ : SurjectionQuotient I) ≠ ⊤)

/-- Positive nontrivial witness for `factorProp` on any nontrivial type $I$. -/
theorem exists_factorProp :
    ∃ ϕ : I → I, ¬ Function.Injective ϕ ∧ ∃ a : RelTwistedArrow I, factorProp ϕ a := by
  obtain ⟨ϕ, hϕ⟩ := exists_not_injective_self I
  exact ⟨ϕ, hϕ, topTop I, le_top⟩

/-- Negative nontrivial witness for `factorProp` on any nontrivial type $I$. -/
theorem exists_not_factorProp :
    ∃ ϕ : I → I, Function.Surjective ϕ ∧ ∃ a : RelTwistedArrow I, ¬ factorProp ϕ a := by
  refine ⟨id, Function.surjective_id, botBot I, ?_⟩
  rw [factorProp_iff, SurjectionQuotient.ofMap_id, botBot_tgt, top_le_iff]
  exact (bot_ne_top : (⊥ : SurjectionQuotient I) ≠ ⊤)

/-- Positive nontrivial witness for `sourceFactorProp` on nontrivial $I$. -/
theorem exists_sourceFactorProp :
    ∃ ϕ : I → I, ¬ Function.Injective ϕ ∧ ∃ a : RelTwistedArrow I, sourceFactorProp ϕ a := by
  obtain ⟨ϕ, hϕ⟩ := exists_not_injective_self I
  exact ⟨ϕ, hϕ, ⟨⊤, ⊥, bot_le⟩, le_top⟩

/-- Negative nontrivial witness for `sourceFactorProp` on nontrivial $I$. -/
theorem exists_not_sourceFactorProp :
    ∃ ϕ : I → I, Function.Surjective ϕ ∧ ∃ a : RelTwistedArrow I, ¬ sourceFactorProp ϕ a := by
  refine ⟨id, Function.surjective_id, botBot I, ?_⟩
  rw [sourceFactorProp_iff, SurjectionQuotient.ofMap_id, botBot_src, top_le_iff]
  exact (bot_ne_top : (⊥ : SurjectionQuotient I) ≠ ⊤)

/-- Positive nontrivial witness for `topSourceProp` distinct from `topTop I`. -/
theorem exists_topSourceProp : ∃ a : RelTwistedArrow I, a ≠ topTop I ∧ topSourceProp I a :=
  ⟨⟨⊤, ⊥, bot_le⟩, fun h ↦ (bot_ne_top : (⊥ : SurjectionQuotient I) ≠ ⊤)
    (congrArg RelTwistedArrow.tgt h), rfl⟩

/-- Negative nontrivial witness for `topSourceProp` on any nontrivial type $I$. -/
theorem exists_not_topSourceProp : ∃ a : RelTwistedArrow I, ¬ topSourceProp I a :=
  ⟨botBot I, (bot_ne_top : (⊥ : SurjectionQuotient I) ≠ ⊤)⟩

/-- Positive nontrivial witness for `cardGtOneProp` on any nontrivial type $I$. -/
theorem exists_cardGtOneProp : ∃ a : RelTwistedArrow I, cardGtOneProp I a :=
  ⟨topTop I, (top_ne_bot : (⊤ : SurjectionQuotient I) ≠ ⊥)⟩

/-- Negative nontrivial witness for `cardGtOneProp` on any nontrivial type $I$. -/
theorem exists_not_cardGtOneProp : ∃ a : RelTwistedArrow I, a ≠ topTop I ∧ ¬ cardGtOneProp I a :=
  ⟨botBot I, fun h ↦ (bot_ne_top : (⊥ : SurjectionQuotient I) ≠ ⊤)
    (congrArg RelTwistedArrow.src h), not_not.mpr rfl⟩

/-- Positive nontrivial witness for `botTargetProp` distinct from `botBot I`. -/
theorem exists_botTargetProp : ∃ a : RelTwistedArrow I, a ≠ botBot I ∧ botTargetProp I a :=
  ⟨⟨⊤, ⊥, bot_le⟩, fun h ↦ (top_ne_bot : (⊤ : SurjectionQuotient I) ≠ ⊥)
    (congrArg RelTwistedArrow.src h), rfl⟩

/-- Negative nontrivial witness for `botTargetProp` on any nontrivial type $I$. -/
theorem exists_not_botTargetProp : ∃ a : RelTwistedArrow I, ¬ botTargetProp I a :=
  ⟨topTop I, (top_ne_bot : (⊤ : SurjectionQuotient I) ≠ ⊥)⟩

end Witnesses

end RelTwistedArrowDecomposition

end PaperLib.CategoryTheory.RelTwistedArrow
