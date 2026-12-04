module

public import PaperLib.Order.CompleteLattice.ObjectOrientedConcept
public import PaperLib.Order.DoubleBooleanAlgebra.PrimeIdeal

/-!
# Semiconcept and Protoconcept Embeddings of Double Boolean Algebras

This module develops bottom/top negation order laws for double Boolean algebras, idempotence and
generator characterizations for classical semiconcepts and formal concepts, Wille's canonical
quasi-injective protoconcept representation into the standard context, and Balbiani's injective
semiconcept embedding theorem for pure double Boolean algebras.

## Main declarations

- Bottom/top negation order laws (`Order.DoubleBooleanAlgebra`):
  `inf_eq_bot_imp_infPart_dbaLE_neg`, `infPart_dbaLE_neg_imp_inf_dbaLE_bot`,
  `sup_eq_top_imp_opp_dbaLE_supPart`, `opp_dbaLE_supPart_imp_top_dbaLE_sup`,
  `inf_eq_bot_iff_infPart_dbaLE_neg`, `sup_eq_top_iff_opp_dbaLE_supPart`.
- Semiconcept idempotence, concepts, and generators (`Concept`):
  `Semiconcept.inf_self_eq_iff`, `Semiconcept.sup_self_eq_iff`, `Concept.toSemiconcept`,
  `Concept.toSemiconcept_injective`, `Semiconcept.isConcept_iff_inf_and_sup`,
  `Concept.equivPureIdempotentSemiconcept`, `Semiconcept.ofObj`, `Semiconcept.ofProp`,
  `Semiconcept.ofObj_inf_self`, `Semiconcept.ofProp_sup_self`, `Semiconcept.ofObj_injective`,
  `Semiconcept.ofProp_injective`, `Semiconcept.ofObj_dbaLE_ofProp_iff`.
- Standard protoconcept and semiconcept embeddings (`Order.DoubleBooleanAlgebra`):
  `standardProtoconcept`, `standardProtoconceptHom`, `standardProtoconceptHom_isQuasiInjective`,
  `standardSemiconcept`, `standardSemiconceptHom`, `standardSemiconceptHom_isQuasiInjective`,
  `standardSemiconceptHom_injective`, `exists_bool_standardSemiconcept_embedding`, and
  `semiconcept_fin2_standard_embedding`.
-/

public section

namespace Order.DoubleBooleanAlgebra

open scoped Order.DoubleBooleanAlgebra

/-! ### Bottom and top negation order laws -/

section BottomTopNegOrder

variable {D : Type*} [DoubleBooleanAlgebra D]

private lemma infSubalgebra_le_of_inf_compl_eq_bot {a b : InfSubalgebra D}
    (h : a ⊓ bᶜ = ⊥) : a ≤ b := by
  calc a = a ⊓ (b ⊔ bᶜ) := by rw [sup_compl_eq_top, inf_top_eq]
    _ = (a ⊓ b) ⊔ (a ⊓ bᶜ) := inf_sup_left a b bᶜ
    _ = a ⊓ b := by rw [h, sup_bot_eq]
    _ ≤ b := inf_le_right

private lemma supSubalgebra_le_of_compl_sup_eq_top {a b : SupSubalgebra D}
    (h : aᶜ ⊔ b = ⊤) : a ≤ b := by
  calc a = a ⊓ ⊤ := (inf_top_eq a).symm
    _ = a ⊓ (aᶜ ⊔ b) := by rw [h]
    _ = (a ⊓ aᶜ) ⊔ (a ⊓ b) := inf_sup_left a aᶜ b
    _ = a ⊓ b := by rw [inf_compl_eq_bot, bot_sup_eq]
    _ ≤ b := inf_le_right

/-- In any double Boolean algebra, $a \sqcap b = \bot$ implies $a \sqcap a \sqsubseteq \neg b$. -/
theorem inf_eq_bot_imp_infPart_dbaLE_neg {a b : D} (h : a ⊓ b = ⊥) : a ⊓ a ⊑ neg b := by
  have hinf : toInfSubalgebra a ⊓ toInfSubalgebra b = ⊥ := by
    apply InfSubalgebra.ext
    simpa [InfSubalgebra.coe_inf, toInfSubalgebra_coe, InfSubalgebra.coe_bot,
      inf_self_inf, inf_inf_self] using h
  have hle : toInfSubalgebra a ≤ (toInfSubalgebra b)ᶜ := by
    have h' : toInfSubalgebra a ⊓ ((toInfSubalgebra b)ᶜ)ᶜ = ⊥ := by
      simpa [compl_compl] using hinf
    exact infSubalgebra_le_of_inf_compl_eq_bot h'
  have hle' := (InfSubalgebra.le_iff_dbaLE _ _).mp hle
  simpa [toInfSubalgebra_coe, InfSubalgebra.coe_compl, neg_inf_self] using hle'

/-- In any double Boolean algebra, $a \sqcap a \sqsubseteq \neg b$ implies
$a \sqcap b \sqsubseteq \bot$. -/
theorem infPart_dbaLE_neg_imp_inf_dbaLE_bot {a b : D} (h : a ⊓ a ⊑ neg b) : a ⊓ b ⊑ ⊥ := by
  have h1 := inf_dbaLE_inf_right h b
  rwa [inf_self_inf, inf_comm (neg b) b, inf_neg_self] at h1

/-- In any double Boolean algebra, $a \sqcup b = \top$ implies $\lrcorner b \sqsubseteq a \sqcup a$.
-/
theorem sup_eq_top_imp_opp_dbaLE_supPart {a b : D} (h : a ⊔ b = ⊤) : opp b ⊑ a ⊔ a := by
  have hsup : toSupSubalgebra a ⊔ toSupSubalgebra b = ⊤ := by
    apply SupSubalgebra.ext
    simpa [SupSubalgebra.coe_sup, toSupSubalgebra_coe, SupSubalgebra.coe_top,
      sup_self_sup, sup_sup_self] using h
  have hle : (toSupSubalgebra b)ᶜ ≤ toSupSubalgebra a := by
    have h' : ((toSupSubalgebra b)ᶜ)ᶜ ⊔ toSupSubalgebra a = ⊤ := by
      rw [compl_compl, _root_.sup_comm]
      exact hsup
    exact supSubalgebra_le_of_compl_sup_eq_top h'
  have hle' := (SupSubalgebra.le_iff_dbaLE _ _).mp hle
  simpa [toSupSubalgebra_coe, SupSubalgebra.coe_compl, opp_sup_self] using hle'

/-- In any double Boolean algebra, $\lrcorner b \sqsubseteq a \sqcup a$ implies
$\top \sqsubseteq a \sqcup b$. -/
theorem opp_dbaLE_supPart_imp_top_dbaLE_sup {a b : D} (h : opp b ⊑ a ⊔ a) : ⊤ ⊑ a ⊔ b := by
  have h1 := sup_dbaLE_sup_right h b
  rwa [sup_comm (opp b) b, sup_opp_self, sup_comm (a ⊔ a) b, sup_sup_self, sup_comm] at h1

/-- In a contextual double Boolean algebra, $a \sqcap b = \bot \iff a \sqcap a \sqsubseteq \neg b$.
-/
theorem inf_eq_bot_iff_infPart_dbaLE_neg [IsContextual D] {a b : D} :
    a ⊓ b = ⊥ ↔ a ⊓ a ⊑ neg b :=
  ⟨inf_eq_bot_imp_infPart_dbaLE_neg,
    fun h ↦ IsContextual.le_antisymm (infPart_dbaLE_neg_imp_inf_dbaLE_bot h) (bot_dbaLE _)⟩

/-- In a contextual double Boolean algebra,
$a \sqcup b = \top \iff \lrcorner b \sqsubseteq a \sqcup a$. -/
theorem sup_eq_top_iff_opp_dbaLE_supPart [IsContextual D] {a b : D} :
    a ⊔ b = ⊤ ↔ opp b ⊑ a ⊔ a :=
  ⟨sup_eq_top_imp_opp_dbaLE_supPart,
    fun h ↦ IsContextual.le_antisymm (dbaLE_top _) (opp_dbaLE_supPart_imp_top_dbaLE_sup h)⟩

end BottomTopNegOrder

end Order.DoubleBooleanAlgebra

/-! ### Classical semiconcepts, formal concepts, and generators -/

namespace Concept

open Function Order Order.DoubleBooleanAlgebra Set
open scoped Order.DoubleBooleanAlgebra

section SemiconceptLaws

variable {α β : Type*} {r : α → β → Prop}

/-- A classical semiconcept `s` is meet-idempotent ($s \sqcap s = s$) iff its intent is the
upper polar of its extent ($A' = B$). -/
theorem Semiconcept.inf_self_eq_iff (s : Semiconcept α β r) :
    s ⊓ s = s ↔ upperPolar r s.extent = s.intent := by
  refine ⟨fun h ↦ ?_, fun h ↦ Semiconcept.ext (by simp) (by simp [h])⟩
  have hi := congrArg Semiconcept.intent h
  simpa using hi

/-- A classical semiconcept `s` is join-idempotent ($s \sqcup s = s$) iff its extent is the
lower polar of its intent ($B' = A$). -/
theorem Semiconcept.sup_self_eq_iff (s : Semiconcept α β r) :
    s ⊔ s = s ↔ lowerPolar r s.intent = s.extent := by
  refine ⟨fun h ↦ ?_, fun h ↦ Semiconcept.ext (by simp [h]) (by simp)⟩
  have he := congrArg Semiconcept.extent h
  simpa using he

/-- Canonical embedding of a formal concept `Concept α β r` into `Semiconcept α β r`. -/
def toSemiconcept (c : Concept α β r) : Semiconcept α β r :=
  ⟨c.extent, c.intent, Or.inl c.upperPolar_extent⟩

/-- Definitional unfolding of `Concept.toSemiconcept`. -/
theorem toSemiconcept_def (c : Concept α β r) :
    c.toSemiconcept = ⟨c.extent, c.intent, Or.inl c.upperPolar_extent⟩ := by
  rfl

@[simp, grind =] theorem toSemiconcept_extent (c : Concept α β r) :
    c.toSemiconcept.extent = c.extent := by
  rfl

@[simp, grind =] theorem toSemiconcept_intent (c : Concept α β r) :
    c.toSemiconcept.intent = c.intent := by
  rfl

/-- `Concept.toSemiconcept` is injective. -/
theorem toSemiconcept_injective :
    Injective (toSemiconcept (α := α) (β := β) (r := r)) := fun _ _ h ↦
  Concept.ext (congrArg Semiconcept.extent h)

/-- A semiconcept `s` is a formal concept ($A' = B$ and $B' = A$) iff it is both meet- and
join-idempotent ($s \sqcap s = s$ and $s \sqcup s = s$). -/
theorem Semiconcept.isConcept_iff_inf_and_sup (s : Semiconcept α β r) :
    (upperPolar r s.extent = s.intent ∧ lowerPolar r s.intent = s.extent) ↔
      (s ⊓ s = s ∧ s ⊔ s = s) := by
  rw [Semiconcept.inf_self_eq_iff, Semiconcept.sup_self_eq_iff]

/-- Equivalence between `Concept α β r` and the doubly idempotent semiconcepts
`{ s : Semiconcept α β r // s ⊓ s = s ∧ s ⊔ s = s }`. -/
def equivPureIdempotentSemiconcept :
    Concept α β r ≃ { s : Semiconcept α β r // s ⊓ s = s ∧ s ⊔ s = s } where
  toFun c :=
    ⟨c.toSemiconcept,
      (Semiconcept.inf_self_eq_iff _).mpr c.upperPolar_extent,
      (Semiconcept.sup_self_eq_iff _).mpr c.lowerPolar_intent⟩
  invFun s :=
    ⟨s.1.extent, s.1.intent,
      (Semiconcept.inf_self_eq_iff s.1).mp s.2.1,
      (Semiconcept.sup_self_eq_iff s.1).mp s.2.2⟩
  left_inv _ := Concept.ext rfl
  right_inv _ := Subtype.ext (Semiconcept.ext rfl rfl)

@[simp, grind =] theorem equivPureIdempotentSemiconcept_apply (c : Concept α β r) :
    (equivPureIdempotentSemiconcept c).1 = c.toSemiconcept := by
  rfl

/-- Explicit formula for the inverse of `Concept.equivPureIdempotentSemiconcept`. -/
theorem equivPureIdempotentSemiconcept_symm_apply
    (s : { s : Semiconcept α β r // s ⊓ s = s ∧ s ⊔ s = s }) :
    equivPureIdempotentSemiconcept.symm s =
      ⟨s.1.extent, s.1.intent,
        (Semiconcept.inf_self_eq_iff s.1).mp s.2.1,
        (Semiconcept.sup_self_eq_iff s.1).mp s.2.2⟩ := by
  rfl

@[simp, grind =] theorem equivPureIdempotentSemiconcept_symm_apply_extent
    (s : { s : Semiconcept α β r // s ⊓ s = s ∧ s ⊔ s = s }) :
    (equivPureIdempotentSemiconcept.symm s).extent = s.1.extent := by
  rfl

@[simp, grind =] theorem equivPureIdempotentSemiconcept_symm_apply_intent
    (s : { s : Semiconcept α β r // s ⊓ s = s ∧ s ⊔ s = s }) :
    (equivPureIdempotentSemiconcept.symm s).intent = s.1.intent := by
  rfl

end SemiconceptLaws

section SemiconceptGenerators

variable {α β : Type*}

/-- The object-generated semiconcept $(\{g\}, \{g\}')$ of a single object `g : α`. -/
def Semiconcept.ofObj (r : α → β → Prop) (g : α) : Semiconcept α β r :=
  ⟨{g}, upperPolar r {g}, Or.inl rfl⟩

/-- Definitional unfolding of `Semiconcept.ofObj`. -/
theorem Semiconcept.ofObj_def (r : α → β → Prop) (g : α) :
    Semiconcept.ofObj r g = ⟨{g}, upperPolar r {g}, Or.inl rfl⟩ := by
  rfl

@[simp, grind =] theorem Semiconcept.ofObj_extent (r : α → β → Prop) (g : α) :
    (Semiconcept.ofObj r g).extent = {g} := by
  rfl

@[simp, grind =] theorem Semiconcept.ofObj_intent (r : α → β → Prop) (g : α) :
    (Semiconcept.ofObj r g).intent = upperPolar r {g} := by
  rfl

/-- The property-generated semiconcept $(\{m\}', \{m\})$ of a single property `m : β`. -/
def Semiconcept.ofProp (r : α → β → Prop) (m : β) : Semiconcept α β r :=
  ⟨lowerPolar r {m}, {m}, Or.inr rfl⟩

/-- Definitional unfolding of `Semiconcept.ofProp`. -/
theorem Semiconcept.ofProp_def (r : α → β → Prop) (m : β) :
    Semiconcept.ofProp r m = ⟨lowerPolar r {m}, {m}, Or.inr rfl⟩ := by
  rfl

@[simp, grind =] theorem Semiconcept.ofProp_extent (r : α → β → Prop) (m : β) :
    (Semiconcept.ofProp r m).extent = lowerPolar r {m} := by
  rfl

@[simp, grind =] theorem Semiconcept.ofProp_intent (r : α → β → Prop) (m : β) :
    (Semiconcept.ofProp r m).intent = {m} := by
  rfl

/-- Every object-generated semiconcept is meet-idempotent: `ofObj r g ⊓ ofObj r g = ofObj r g`. -/
@[simp, grind =] theorem Semiconcept.ofObj_inf_self (r : α → β → Prop) (g : α) :
    Semiconcept.ofObj r g ⊓ Semiconcept.ofObj r g = Semiconcept.ofObj r g :=
  Semiconcept.ext (by simp) (by simp)

/-- Every property-generated semiconcept is join-idempotent:
`ofProp r m ⊔ ofProp r m = ofProp r m`. -/
@[simp, grind =] theorem Semiconcept.ofProp_sup_self (r : α → β → Prop) (m : β) :
    Semiconcept.ofProp r m ⊔ Semiconcept.ofProp r m = Semiconcept.ofProp r m :=
  Semiconcept.ext (by simp) (by simp)

/-- `Semiconcept.ofObj r` is injective. -/
theorem Semiconcept.ofObj_injective (r : α → β → Prop) :
    Injective (Semiconcept.ofObj r) := fun _ _ h ↦
  Set.singleton_injective (congrArg Semiconcept.extent h)

/-- `Semiconcept.ofProp r` is injective. -/
theorem Semiconcept.ofProp_injective (r : α → β → Prop) :
    Injective (Semiconcept.ofProp r) := fun _ _ h ↦
  Set.singleton_injective (congrArg Semiconcept.intent h)

/-- Order characterization between object- and property-generated semiconcepts:
`ofObj r g ⊑ ofProp r m ↔ r g m`. -/
@[grind =] theorem Semiconcept.ofObj_dbaLE_ofProp_iff
    {r : α → β → Prop} (g : α) (m : β) :
    Semiconcept.ofObj r g ⊑ Semiconcept.ofProp r m ↔ r g m := by
  rw [Semiconcept.dbaLE_iff, Semiconcept.ofObj_extent, Semiconcept.ofProp_extent,
    Semiconcept.ofProp_intent, Semiconcept.ofObj_intent]
  simp only [Set.singleton_subset_iff, mem_lowerPolar_singleton, mem_upperPolar_singleton,
    and_self]

end SemiconceptGenerators

end Concept

/-! ### Wille's standard protoconcept embedding and Balbiani's semiconcept embedding -/

namespace Order.DoubleBooleanAlgebra

open scoped Order.DoubleBooleanAlgebra

section StandardProtoconcept

variable {D : Type*} [DoubleBooleanAlgebra D]

private lemma standardProtoconcept_compat (x : D) :
    lowerPolar (standardRel (D := D))
        (upperPolar (standardRel (D := D)) (PrimaryFilter.basicSet x)) =
      lowerPolar (standardRel (D := D)) (PrimaryIdeal.basicSet x) := by
  rw [PrimaryFilter.upperPolar_basicSet x, PrimaryIdeal.lowerPolar_basicSet ((x ⊓ x) ⊔ (x ⊓ x)),
    PrimaryIdeal.lowerPolar_basicSet x, PrimaryFilter.basicSet_infPart, sup_idem_sup,
    inf_self_sup_self]

/-- Wille's canonical protoconcept $(F_x, I_x)$ in the standard context $\mathbb{K}(\mathbf{D})$
associated to an element `x : D`. -/
def standardProtoconcept (x : D) :
    Concept.Protoconcept (PrimaryFilter D) (PrimaryIdeal D) (standardRel (D := D)) where
  extent := PrimaryFilter.basicSet x
  intent := PrimaryIdeal.basicSet x
  lowerPolar_upperPolar_extent := standardProtoconcept_compat x

/-- Definitional unfolding of `standardProtoconcept`. -/
theorem standardProtoconcept_def (x : D) :
    standardProtoconcept x =
      ⟨PrimaryFilter.basicSet x, PrimaryIdeal.basicSet x, by
        rw [PrimaryFilter.upperPolar_basicSet x,
          PrimaryIdeal.lowerPolar_basicSet ((x ⊓ x) ⊔ (x ⊓ x)),
          PrimaryIdeal.lowerPolar_basicSet x, PrimaryFilter.basicSet_infPart, sup_idem_sup,
          inf_self_sup_self]⟩ := by
  rfl

@[simp, grind =] theorem standardProtoconcept_extent (x : D) :
    (standardProtoconcept x).extent = PrimaryFilter.basicSet x := by
  rfl

@[simp, grind =] theorem standardProtoconcept_intent (x : D) :
    (standardProtoconcept x).intent = PrimaryIdeal.basicSet x := by
  rfl

variable (D) in
/-- Wille's standard protoconcept homomorphism
$\mathbf{D} \to \mathfrak{P}(\mathbb{K}(\mathbf{D}))$, mapping $x \mapsto (F_x, I_x)$. -/
def standardProtoconceptHom :
    DoubleBooleanHom D
      (Concept.Protoconcept (PrimaryFilter D) (PrimaryIdeal D) (standardRel (D := D))) where
  toFun := standardProtoconcept
  map_inf' x y := by
    apply Concept.Protoconcept.ext
    · simp [PrimaryFilter.basicSet_inter_inf]
    · simp only [standardProtoconcept_intent, Concept.Protoconcept.inf_intent,
        standardProtoconcept_extent, PrimaryFilter.basicSet_inter_inf,
        PrimaryFilter.upperPolar_basicSet, inf_idem_inf, PrimaryIdeal.basicSet_supPart]
  map_sup' x y := by
    apply Concept.Protoconcept.ext
    · simp only [standardProtoconcept_extent, Concept.Protoconcept.sup_extent,
        standardProtoconcept_intent, PrimaryIdeal.basicSet_inter_sup,
        PrimaryIdeal.lowerPolar_basicSet, sup_idem_sup, PrimaryFilter.basicSet_infPart]
    · simp [PrimaryIdeal.basicSet_inter_sup]
  map_neg' x := by
    apply Concept.Protoconcept.ext
    · simp [PrimaryFilter.basicSet_compl]
    · simp only [standardProtoconcept_intent, Concept.Protoconcept.neg_intent,
        standardProtoconcept_extent, PrimaryFilter.basicSet_compl,
        PrimaryFilter.upperPolar_basicSet, neg_inf_neg_self, PrimaryIdeal.basicSet_supPart]
  map_opp' x := by
    apply Concept.Protoconcept.ext
    · simp only [standardProtoconcept_extent, Concept.Protoconcept.opp_extent,
        standardProtoconcept_intent, PrimaryIdeal.basicSet_compl,
        PrimaryIdeal.lowerPolar_basicSet, opp_sup_opp_self, PrimaryFilter.basicSet_infPart]
    · simp [PrimaryIdeal.basicSet_compl]
  map_top' := Concept.Protoconcept.ext PrimaryFilter.basicSet_top PrimaryIdeal.basicSet_top
  map_bot' := Concept.Protoconcept.ext PrimaryFilter.basicSet_bot PrimaryIdeal.basicSet_bot

/-- Evaluation of `standardProtoconceptHom D` on `x : D`. -/
theorem standardProtoconceptHom_apply (x : D) :
    standardProtoconceptHom D x = standardProtoconcept x := by
  rfl

@[simp, grind =] theorem standardProtoconceptHom_extent (x : D) :
    (standardProtoconceptHom D x).extent = PrimaryFilter.basicSet x := by
  rfl

@[simp, grind =] theorem standardProtoconceptHom_intent (x : D) :
    (standardProtoconceptHom D x).intent = PrimaryIdeal.basicSet x := by
  rfl

/-- Wille's representation theorem: `standardProtoconceptHom D` is quasi-injective, i.e.,
$x \sqsubseteq y \iff (F_x, I_x) \sqsubseteq (F_y, I_y)$. -/
theorem standardProtoconceptHom_isQuasiInjective :
    (standardProtoconceptHom D).IsQuasiInjective := by
  intro x y
  refine ⟨(standardProtoconceptHom D).map_dbaLE, fun h ↦ ?_⟩
  rw [Concept.Protoconcept.dbaLE_iff, standardProtoconceptHom_extent,
    standardProtoconceptHom_intent, standardProtoconceptHom_extent,
    standardProtoconceptHom_intent] at h
  by_contra hnot
  rw [dbaLE_iff_infPart_and_supPart] at hnot
  rcases not_and_or.mp hnot with hinf | hsup
  · have hprop : (Filter.generate ({x ⊓ neg y} : Set D)).IsProper := by
      rw [Filter.isProper_iff_bot_notMem]
      intro hbot
      have hle := Set.ext_iff.mp (Filter.generate_singleton (x ⊓ neg y)) ⊥ |>.mp hbot
      have heq : x ⊓ neg y = ⊥ := by
        have h1 := hle.1
        rw [inf_bot, inf_self_idem, inf_idem_inf] at h1
        exact h1.symm
      have hba : toInfSubalgebra x ⊓ (toInfSubalgebra y)ᶜ = ⊥ := by
        apply InfSubalgebra.ext
        simpa [InfSubalgebra.coe_inf, InfSubalgebra.coe_compl, toInfSubalgebra_coe,
          InfSubalgebra.coe_bot, neg_inf_self, inf_self_inf] using heq
      exact hinf (infSubalgebra_le_of_inf_compl_eq_bot hba)
    obtain ⟨G, hFG⟩ := hprop.exists_le_primaryFilter
    have hmem : x ⊓ neg y ∈ G :=
      hFG (Filter.subset_generate ({x ⊓ neg y} : Set D) (Set.mem_singleton _))
    rw [PrimaryFilter.inf_mem_iff, PrimaryFilter.neg_mem_iff] at hmem
    exact hmem.2 (h.1 hmem.1)
  · have hprop : (Ideal.generate ({opp x ⊔ y} : Set D)).IsProper := by
      rw [Ideal.isProper_iff_top_notMem]
      intro htop
      have hle := Set.ext_iff.mp (Ideal.generate_singleton (opp x ⊔ y)) ⊤ |>.mp htop
      have heq : opp x ⊔ y = ⊤ := by
        have h2 := hle.2
        rw [top_sup, sup_idem_sup, sup_idem_sup] at h2
        exact h2.symm
      have hba : (toSupSubalgebra x)ᶜ ⊔ toSupSubalgebra y = ⊤ := by
        apply SupSubalgebra.ext
        simpa [SupSubalgebra.coe_sup, SupSubalgebra.coe_compl, toSupSubalgebra_coe,
          SupSubalgebra.coe_top, opp_sup_self, sup_sup_self] using heq
      exact hsup (supSubalgebra_le_of_compl_sup_eq_top hba)
    obtain ⟨J, hIJ⟩ := hprop.exists_le_primaryIdeal
    have hmem : opp x ⊔ y ∈ J :=
      hIJ (Ideal.subset_generate ({opp x ⊔ y} : Set D) (Set.mem_singleton _))
    rw [PrimaryIdeal.sup_mem_iff, PrimaryIdeal.opp_mem_iff] at hmem
    exact hmem.1 (h.2 hmem.2)

end StandardProtoconcept

section StandardSemiconcept

variable {D : Type*} [DoubleBooleanAlgebra D] [IsPure D]

private lemma standardSemiconcept_compat (x : D) :
    upperPolar (standardRel (D := D)) (PrimaryFilter.basicSet x) = PrimaryIdeal.basicSet x ∨
      lowerPolar (standardRel (D := D)) (PrimaryIdeal.basicSet x) = PrimaryFilter.basicSet x := by
  rcases IsPure.inf_self_or_sup_self x with hx | hx
  · left
    rw [PrimaryFilter.upperPolar_basicSet x, hx, PrimaryIdeal.basicSet_supPart]
  · right
    rw [PrimaryIdeal.lowerPolar_basicSet x, hx, PrimaryFilter.basicSet_infPart]

/-- The canonical semiconcept $(F_x, I_x)$ in the standard context $\mathbb{K}(\mathbf{D})$
associated to an element `x : D` of a pure double Boolean algebra. -/
def standardSemiconcept (x : D) :
    Concept.Semiconcept (PrimaryFilter D) (PrimaryIdeal D) (standardRel (D := D)) where
  extent := PrimaryFilter.basicSet x
  intent := PrimaryIdeal.basicSet x
  upperPolar_eq_or_lowerPolar_eq := standardSemiconcept_compat x

/-- Definitional unfolding of `standardSemiconcept`. -/
theorem standardSemiconcept_def (x : D) :
    standardSemiconcept x =
      ⟨PrimaryFilter.basicSet x, PrimaryIdeal.basicSet x, by
        rcases IsPure.inf_self_or_sup_self x with hx | hx
        · left
          rw [PrimaryFilter.upperPolar_basicSet x, hx, PrimaryIdeal.basicSet_supPart]
        · right
          rw [PrimaryIdeal.lowerPolar_basicSet x, hx, PrimaryFilter.basicSet_infPart]⟩ := by
  rfl

@[simp, grind =] theorem standardSemiconcept_extent (x : D) :
    (standardSemiconcept x).extent = PrimaryFilter.basicSet x := by
  rfl

@[simp, grind =] theorem standardSemiconcept_intent (x : D) :
    (standardSemiconcept x).intent = PrimaryIdeal.basicSet x := by
  rfl

variable (D) in
/-- Balbiani's standard semiconcept homomorphism
$\mathbf{D} \to \mathfrak{S}(\mathbb{K}(\mathbf{D}))$, mapping $x \mapsto (F_x, I_x)$. -/
def standardSemiconceptHom :
    DoubleBooleanHom D
      (Concept.Semiconcept (PrimaryFilter D) (PrimaryIdeal D) (standardRel (D := D))) where
  toFun := standardSemiconcept
  map_inf' x y := by
    apply Concept.Semiconcept.ext
    · simp
    · simp only [standardSemiconcept_intent, Concept.Semiconcept.inf_intent,
        standardSemiconcept_extent, PrimaryFilter.basicSet_inter_inf,
        PrimaryFilter.upperPolar_basicSet, inf_idem_inf, PrimaryIdeal.basicSet_supPart]
  map_sup' x y := by
    apply Concept.Semiconcept.ext
    · simp only [standardSemiconcept_extent, Concept.Semiconcept.sup_extent,
        standardSemiconcept_intent, PrimaryIdeal.basicSet_inter_sup,
        PrimaryIdeal.lowerPolar_basicSet, sup_idem_sup, PrimaryFilter.basicSet_infPart]
    · simp
  map_neg' x := by
    apply Concept.Semiconcept.ext
    · simp
    · simp only [standardSemiconcept_intent, Concept.Semiconcept.neg_intent,
        standardSemiconcept_extent, PrimaryFilter.basicSet_compl,
        PrimaryFilter.upperPolar_basicSet, neg_inf_neg_self, PrimaryIdeal.basicSet_supPart]
  map_opp' x := by
    apply Concept.Semiconcept.ext
    · simp only [standardSemiconcept_extent, Concept.Semiconcept.opp_extent,
        standardSemiconcept_intent, PrimaryIdeal.basicSet_compl,
        PrimaryIdeal.lowerPolar_basicSet, opp_sup_opp_self, PrimaryFilter.basicSet_infPart]
    · simp
  map_top' := Concept.Semiconcept.ext PrimaryFilter.basicSet_top PrimaryIdeal.basicSet_top
  map_bot' := Concept.Semiconcept.ext PrimaryFilter.basicSet_bot PrimaryIdeal.basicSet_bot

/-- Evaluation of `standardSemiconceptHom D` on `x : D`. -/
theorem standardSemiconceptHom_apply (x : D) :
    standardSemiconceptHom D x = standardSemiconcept x := by
  rfl

@[simp, grind =] theorem standardSemiconceptHom_extent (x : D) :
    (standardSemiconceptHom D x).extent = PrimaryFilter.basicSet x := by
  rfl

@[simp, grind =] theorem standardSemiconceptHom_intent (x : D) :
    (standardSemiconceptHom D x).intent = PrimaryIdeal.basicSet x := by
  rfl

/-- `standardSemiconceptHom D` is quasi-injective for every pure double Boolean algebra `D`. -/
theorem standardSemiconceptHom_isQuasiInjective :
    (standardSemiconceptHom D).IsQuasiInjective := by
  intro x y
  rw [standardProtoconceptHom_isQuasiInjective x y, Concept.Protoconcept.dbaLE_iff,
    Concept.Semiconcept.dbaLE_iff]
  simp only [standardProtoconceptHom_extent, standardProtoconceptHom_intent,
    standardSemiconceptHom_extent, standardSemiconceptHom_intent]

/-- **Balbiani's Semiconcept Embedding Theorem**: every pure double Boolean algebra `D` embeds
injectively into the semiconcept algebra of its standard context $\mathbb{K}(\mathbf{D})$ via
`standardSemiconceptHom D`. -/
theorem standardSemiconceptHom_injective : Function.Injective (standardSemiconceptHom D) :=
  DoubleBooleanHom.injective_of_isQuasiInjective standardSemiconceptHom_isQuasiInjective

end StandardSemiconcept

/-! ### Concrete finite non-vacuity witnesses -/

section FiniteWitness

/-- Concrete Boolean witness: on `Bool` equipped with its canonical `BooleanAlgebra`-induced
pure double Boolean algebra structure, `standardSemiconceptHom Bool` is injective and maps into
a nontrivial semiconcept algebra. -/
theorem exists_bool_standardSemiconcept_embedding :
    ∃ (D : DoubleBooleanAlgebra Bool) (hP : @IsPure Bool D),
      @Function.Injective Bool
        (Concept.Semiconcept (@PrimaryFilter Bool D) (@PrimaryIdeal Bool D)
          (@standardRel Bool D))
        (@standardSemiconceptHom Bool D hP) ∧
      Nontrivial (Concept.Semiconcept (@PrimaryFilter Bool D) (@PrimaryIdeal Bool D)
        (@standardRel Bool D)) := by
  let _ : DoubleBooleanAlgebra Bool := BooleanAlgebra.toDoubleBooleanAlgebra
  let _ : IsPure Bool := BooleanAlgebra.isPure_toDoubleBooleanAlgebra
  refine ⟨BooleanAlgebra.toDoubleBooleanAlgebra, BooleanAlgebra.isPure_toDoubleBooleanAlgebra,
    standardSemiconceptHom_injective, ?_⟩
  exact ⟨⟨standardSemiconceptHom Bool true, standardSemiconceptHom Bool false,
    standardSemiconceptHom_injective.ne (by decide)⟩⟩

/-- Concrete non-Boolean pure witness: the semiconcept algebra `Semiconcept (Fin 2) (Fin 2)
(fun _ y ↦ y = 0)` is a nontrivial non-Boolean ($\top \sqcap \top \ne \top$) pure double Boolean
algebra whose standard semiconcept homomorphism embeds injectively into a nontrivial semiconcept
algebra. -/
theorem semiconcept_fin2_standard_embedding :
    let S := Concept.Semiconcept (Fin 2) (Fin 2) (fun (_ : Fin 2) (y : Fin 2) ↦ y = 0)
    Nontrivial S ∧
      (⊤ : S) ⊓ ⊤ ≠ ⊤ ∧
      Function.Injective (standardSemiconceptHom S) ∧
      Nontrivial
        (Concept.Semiconcept (PrimaryFilter S) (PrimaryIdeal S) (standardRel (D := S))) := by
  intro S
  have htb : (⊤ : S) ≠ ⊥ := fun h ↦ by
    have he := congrArg Concept.Semiconcept.extent h
    dsimp only [S] at he
    rw [Concept.Semiconcept.top_extent, Concept.Semiconcept.bot_extent] at he
    have h0 : (0 : Fin 2) ∈ (∅ : Set (Fin 2)) := he ▸ Set.mem_univ 0
    exact h0
  have htt : (⊤ : S) ⊓ ⊤ ≠ ⊤ := fun h ↦ by
    have hi := congrArg Concept.Semiconcept.intent h
    dsimp only [S] at hi
    rw [Concept.Semiconcept.inf_intent, Concept.Semiconcept.top_intent,
      Concept.Semiconcept.top_extent, Set.univ_inter] at hi
    have h0 : (0 : Fin 2) ∈ (∅ : Set (Fin 2)) := by
      rw [← hi, _root_.mem_upperPolar_iff]
      intro _ _
      rfl
    exact h0
  have hinj : Function.Injective (standardSemiconceptHom S) := standardSemiconceptHom_injective
  refine ⟨⟨⟨⊤, ⊥, htb⟩⟩, htt, hinj,
    ⟨⟨standardSemiconceptHom S ⊤, standardSemiconceptHom S ⊥, hinj.ne htb⟩⟩⟩

end FiniteWitness

end Order.DoubleBooleanAlgebra
