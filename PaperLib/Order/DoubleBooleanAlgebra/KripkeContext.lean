module

public import PaperLib.Order.DoubleBooleanAlgebra.Operators
public import PaperLib.Order.DoubleBooleanAlgebra.SemiconceptEmbedding
public import PaperLib.Order.Closure.RoughSet.RelationalApprox

/-!
# Relational Semiconcept Operators and Kripke-Context Representation

This module develops the relational complex algebra of classical semiconcepts over an unbundled
Kripke context `(I : G → M → Prop) (R : G → G → Prop) (S : M → M → Prop)`, the canonical Kripke
context `(standardRel, canonicalObjRel, canonicalPropRel)` of a double Boolean algebra with
operators, and Jónsson–Tarski / Balbiani representation theorems for pure double Boolean algebras
with operators and pure topological double Boolean algebras.

## Main declarations

- `Order.DoubleBooleanAlgebra.complexOpI`,
  `Order.DoubleBooleanAlgebra.complexOpC`,
  `Order.DoubleBooleanAlgebra.complexOperators`,
  `Order.DoubleBooleanAlgebra.complexOperators_dualI`,
  `Order.DoubleBooleanAlgebra.complexOperators_dualC`,
  `Order.DoubleBooleanAlgebra.isTopologicalDBA_complexOperators`:
  relational operator pair on `Concept.Semiconcept G M I`, dual relational formulas in terms of
  `PaperLib.RoughSet.upperApprox`, and topological axioms under `[Std.Refl R] [Std.Refl S]
  [IsTrans G R] [IsTrans M S]`.
- `Order.DoubleBooleanAlgebra.ComplexAlgebra`: type-wrapper carrying the complex algebra of
  `Concept.Semiconcept G M I` equipped with `DoubleBooleanAlgebra`, `IsPure`, and
  `DoubleBooleanOperators` instances, `DoubleBooleanIso` `toSemiconceptIso`,
  `DoubleBooleanOpIso` `toSemiconceptOpIso`, and `ComplexAlgebra.instIsTopologicalDBA` /
  `ComplexAlgebra.isTopologicalDBA`.
- `Order.DoubleBooleanAlgebra.canonicalObjRel`,
  `Order.DoubleBooleanAlgebra.canonicalPropRel`: canonical accessibility relations on
  `PrimaryFilter D` and `PrimaryIdeal D`, box-characterizations `canonicalObjRel_iff` and
  `canonicalPropRel_iff`, and basic-set approximation identities
  (`upperApprox_canonicalObjRel_basicSet`, `lowerApprox_canonicalObjRel_basicSet`,
  `upperApprox_canonicalPropRel_basicSet`, `lowerApprox_canonicalPropRel_basicSet`).
- `Order.DoubleBooleanAlgebra.canonicalOpHom`,
  `Order.DoubleBooleanAlgebra.canonicalOpHom_isQuasiInjective`,
  `Order.DoubleBooleanAlgebra.canonicalOpHom_injective`,
  `Order.DoubleBooleanAlgebra.instReflCanonicalObjRel`,
  `Order.DoubleBooleanAlgebra.instReflCanonicalPropRel`,
  `Order.DoubleBooleanAlgebra.instIsTransCanonicalObjRel`,
  `Order.DoubleBooleanAlgebra.instIsTransCanonicalPropRel`,
  `Order.DoubleBooleanAlgebra.canonical_topological_representation`,
  `Order.DoubleBooleanAlgebra.symm_canonicalObjRel_of`,
  `Order.DoubleBooleanAlgebra.symm_canonicalPropRel_of`:
  representation theorems and correspondence between Brouwerian axioms and canonical frame
  properties.
- `Order.DoubleBooleanAlgebra.finTwoRel`,
  `Order.DoubleBooleanAlgebra.finTwo_complexAlgebra_witness`:
  concrete finite non-Boolean, non-symmetric, non-identity topological witness on `Fin 2`.
-/

public section

namespace Order.DoubleBooleanAlgebra

open Concept PaperLib.RoughSet
open scoped DoubleBooleanAlgebra

/-! ### 1. Relational operators on semiconcepts -/

section ComplexOperators

variable {G M : Type*}

/-- The interior-like operator $f_R(A, B) := (\underline{R}(A), \underline{R}(A)')$
on `Semiconcept G M I`. -/
@[expose] def complexOpI (I : G → M → Prop) (R : G → G → Prop) (s : Semiconcept G M I) :
    Semiconcept G M I where
  extent := lowerApprox R s.extent
  intent := upperPolar I (lowerApprox R s.extent)
  upperPolar_eq_or_lowerPolar_eq := Or.inl rfl

/-- Definitional unfolding of `complexOpI`. -/
theorem complexOpI_def (I : G → M → Prop) (R : G → G → Prop) (s : Semiconcept G M I) :
    complexOpI I R s =
      ⟨lowerApprox R s.extent, upperPolar I (lowerApprox R s.extent), Or.inl rfl⟩ := rfl

@[simp, grind =] theorem complexOpI_extent (I : G → M → Prop) (R : G → G → Prop)
    (s : Semiconcept G M I) :
    (complexOpI I R s).extent = lowerApprox R s.extent := rfl

@[simp, grind =] theorem complexOpI_intent (I : G → M → Prop) (R : G → G → Prop)
    (s : Semiconcept G M I) :
    (complexOpI I R s).intent = upperPolar I (lowerApprox R s.extent) := rfl

/-- The closure-like operator $f_S(A, B) := (\underline{S}(B)', \underline{S}(B))$
on `Semiconcept G M I`. -/
@[expose] def complexOpC (I : G → M → Prop) (S : M → M → Prop) (s : Semiconcept G M I) :
    Semiconcept G M I where
  extent := lowerPolar I (lowerApprox S s.intent)
  intent := lowerApprox S s.intent
  upperPolar_eq_or_lowerPolar_eq := Or.inr rfl

/-- Definitional unfolding of `complexOpC`. -/
theorem complexOpC_def (I : G → M → Prop) (S : M → M → Prop) (s : Semiconcept G M I) :
    complexOpC I S s =
      ⟨lowerPolar I (lowerApprox S s.intent), lowerApprox S s.intent, Or.inr rfl⟩ := rfl

@[simp, grind =] theorem complexOpC_extent (I : G → M → Prop) (S : M → M → Prop)
    (s : Semiconcept G M I) :
    (complexOpC I S s).extent = lowerPolar I (lowerApprox S s.intent) := rfl

@[simp, grind =] theorem complexOpC_intent (I : G → M → Prop) (S : M → M → Prop)
    (s : Semiconcept G M I) :
    (complexOpC I S s).intent = lowerApprox S s.intent := rfl

/-- Relational `DoubleBooleanOperators` structure on `Semiconcept G M I` induced by relations
`R : G → G → Prop` and `S : M → M → Prop`. Registered as an `@[instance_reducible] def` (not a
global instance) to avoid typeclass diamonds. -/
@[expose, instance_reducible]
def complexOperators (I : G → M → Prop) (R : G → G → Prop) (S : M → M → Prop) :
    DoubleBooleanOperators (Semiconcept G M I) where
  opI := complexOpI I R
  opC := complexOpC I S
  opI_mono p q hpq := by
    rw [Semiconcept.dbaLE_iff] at hpq ⊢
    have hsub := lowerApprox_mono R hpq.1
    exact ⟨hsub, upperPolar_anti I hsub⟩
  opC_mono p q hpq := by
    rw [Semiconcept.dbaLE_iff] at hpq ⊢
    have hsub := lowerApprox_mono S hpq.2
    exact ⟨lowerPolar_anti I hsub, hsub⟩
  opI_inf p q := by
    apply Semiconcept.ext <;> simp [lowerApprox_inter]
  opC_sup p q := by
    apply Semiconcept.ext <;> simp [lowerApprox_inter]
  opI_neg_bot := by
    apply Semiconcept.ext <;> simp [lowerApprox_univ]
  opC_opp_top := by
    apply Semiconcept.ext <;> simp [lowerApprox_univ]
  opI_inf_self s := by
    apply Semiconcept.ext <;> simp
  opC_sup_self s := by
    apply Semiconcept.ext <;> simp

@[simp] theorem complexOperators_opI (I : G → M → Prop) (R : G → G → Prop)
    (S : M → M → Prop) (s : Semiconcept G M I) :
    @opI _ _ (complexOperators I R S) s = complexOpI I R s := rfl

@[simp] theorem complexOperators_opC (I : G → M → Prop) (R : G → G → Prop)
    (S : M → M → Prop) (s : Semiconcept G M I) :
    @opC _ _ (complexOperators I R S) s = complexOpC I S s := rfl

/-- Explicit formula for the dual interior operator $f_R^{\delta}(A, B) =
(\overline{R}(A), \overline{R}(A)')$ in `complexOperators I R S`. -/
theorem complexOperators_dualI (I : G → M → Prop) (R : G → G → Prop) (S : M → M → Prop)
    (s : Semiconcept G M I) :
    @dualI _ _ (complexOperators I R S) s =
      ⟨upperApprox R s.extent, upperPolar I (upperApprox R s.extent), Or.inl rfl⟩ := by
  let _ : DoubleBooleanOperators (Semiconcept G M I) := complexOperators I R S
  rw [dualI_def]
  apply Semiconcept.ext <;> simp [upperApprox_eq_compl_lowerApprox_compl]

/-- Explicit formula for the dual closure operator $f_S^{\delta}(A, B) =
(\overline{S}(B)', \overline{S}(B))$ in `complexOperators I R S`. -/
theorem complexOperators_dualC (I : G → M → Prop) (R : G → G → Prop) (S : M → M → Prop)
    (s : Semiconcept G M I) :
    @dualC _ _ (complexOperators I R S) s =
      ⟨lowerPolar I (upperApprox S s.intent), upperApprox S s.intent, Or.inr rfl⟩ := by
  let _ : DoubleBooleanOperators (Semiconcept G M I) := complexOperators I R S
  rw [dualC_def]
  apply Semiconcept.ext <;> simp [upperApprox_eq_compl_lowerApprox_compl]

private lemma semiconcept_intent_subset_upperPolar {I : G → M → Prop} (s : Semiconcept G M I) :
    s.intent ⊆ upperPolar I s.extent := by
  rcases s.upperPolar_eq_or_lowerPolar_eq with h | h
  · rw [h]
  · rw [← h]
    exact subset_upperPolar_lowerPolar I s.intent

private lemma semiconcept_extent_subset_lowerPolar {I : G → M → Prop} (s : Semiconcept G M I) :
    s.extent ⊆ lowerPolar I s.intent := by
  rcases s.upperPolar_eq_or_lowerPolar_eq with h | h
  · rw [← h]
    exact subset_lowerPolar_upperPolar I s.extent
  · rw [h]

/-- A reflexive and transitive relational Kripke context `(I, R, S)` induces a topological double
Boolean algebra on `Semiconcept G M I` under `complexOperators I R S`. -/
theorem isTopologicalDBA_complexOperators (I : G → M → Prop) (R : G → G → Prop) (S : M → M → Prop)
    [Std.Refl R] [Std.Refl S] [IsTrans G R] [IsTrans M S] :
    @IsTopologicalDBA _ _ (complexOperators I R S) := by
  let _ : DoubleBooleanOperators (Semiconcept G M I) := complexOperators I R S
  refine ⟨fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_⟩
  · rw [Semiconcept.dbaLE_iff]
    have hsub : lowerApprox R s.extent ⊆ s.extent := lowerApprox_subset R s.extent
    exact ⟨hsub, (semiconcept_intent_subset_upperPolar s).trans (upperPolar_anti I hsub)⟩
  · rw [Semiconcept.dbaLE_iff]
    have hsub : lowerApprox S s.intent ⊆ s.intent := lowerApprox_subset S s.intent
    exact ⟨(semiconcept_extent_subset_lowerPolar s).trans (lowerPolar_anti I hsub), hsub⟩
  · apply Semiconcept.ext <;> simp [lowerApprox_lowerApprox]
  · apply Semiconcept.ext <;> simp [lowerApprox_lowerApprox]

end ComplexOperators

/-! ### 2. Complex algebra `ComplexAlgebra` -/

/-- The complex algebra $\underline{\mathfrak{H}}^{+}(G, M, I, R, S)$ of a Kripke context,
carrying the pure double Boolean algebra `Concept.Semiconcept G M I` together with the relational
operators induced by `R : G → G → Prop` and `S : M → M → Prop`. -/
@[ext]
structure ComplexAlgebra {G M : Type*} (I : G → M → Prop)
    (R : G → G → Prop) (S : M → M → Prop) where
  /-- The underlying classical semiconcept in `Concept.Semiconcept G M I`. -/
  toSemiconcept : Semiconcept G M I

namespace ComplexAlgebra

section Basic

variable {G M : Type*} {I : G → M → Prop} {R : G → G → Prop} {S : M → M → Prop}

/-- Construct an element of `ComplexAlgebra I R S` from a `Semiconcept G M I`. -/
@[expose] def ofSemiconcept (I : G → M → Prop) (R : G → G → Prop) (S : M → M → Prop)
    (s : Semiconcept G M I) : ComplexAlgebra I R S := ⟨s⟩

/-- Definitional unfolding of `ComplexAlgebra.ofSemiconcept`. -/
theorem ofSemiconcept_def (I : G → M → Prop) (R : G → G → Prop) (S : M → M → Prop)
    (s : Semiconcept G M I) :
    ofSemiconcept I R S s = ⟨s⟩ := rfl

@[simp, grind =] theorem toSemiconcept_ofSemiconcept (s : Semiconcept G M I) :
    (ofSemiconcept I R S s).toSemiconcept = s := rfl

@[simp, grind =] theorem ofSemiconcept_toSemiconcept (p : ComplexAlgebra I R S) :
    ofSemiconcept I R S p.toSemiconcept = p := rfl

/-- The extent subset of an element of `ComplexAlgebra I R S`. -/
@[expose] def extent (p : ComplexAlgebra I R S) : Set G := p.toSemiconcept.extent

/-- Definitional unfolding of `ComplexAlgebra.extent`. -/
theorem extent_def (p : ComplexAlgebra I R S) : p.extent = p.toSemiconcept.extent := rfl

/-- The intent subset of an element of `ComplexAlgebra I R S`. -/
@[expose] def intent (p : ComplexAlgebra I R S) : Set M := p.toSemiconcept.intent

/-- Definitional unfolding of `ComplexAlgebra.intent`. -/
theorem intent_def (p : ComplexAlgebra I R S) : p.intent = p.toSemiconcept.intent := rfl

/-- Extensionality for `ComplexAlgebra I R S` via extent and intent. -/
theorem ext' {p q : ComplexAlgebra I R S} (he : p.extent = q.extent) (hi : p.intent = q.intent) :
    p = q :=
  ComplexAlgebra.ext (Semiconcept.ext he hi)

/-- `toSemiconcept` is injective on `ComplexAlgebra I R S`. -/
theorem toSemiconcept_injective :
    Function.Injective (toSemiconcept : ComplexAlgebra I R S → Semiconcept G M I) :=
  fun _ _ h ↦ ComplexAlgebra.ext h

instance instDoubleBooleanAlgebra : DoubleBooleanAlgebra (ComplexAlgebra I R S) where
  min p q := ⟨p.toSemiconcept ⊓ q.toSemiconcept⟩
  max p q := ⟨p.toSemiconcept ⊔ q.toSemiconcept⟩
  neg p := ⟨DoubleBooleanAlgebra.neg p.toSemiconcept⟩
  opp p := ⟨DoubleBooleanAlgebra.opp p.toSemiconcept⟩
  top := ⟨⊤⟩
  bot := ⟨⊥⟩
  inf_self_inf p q := ComplexAlgebra.ext (inf_self_inf p.toSemiconcept q.toSemiconcept)
  inf_comm p q := ComplexAlgebra.ext (inf_comm p.toSemiconcept q.toSemiconcept)
  inf_assoc p q s := ComplexAlgebra.ext (inf_assoc p.toSemiconcept q.toSemiconcept s.toSemiconcept)
  neg_inf_self p := ComplexAlgebra.ext (neg_inf_self p.toSemiconcept)
  inf_sup_self p q := ComplexAlgebra.ext (inf_sup_self p.toSemiconcept q.toSemiconcept)
  inf_bSup_distrib p q s :=
    ComplexAlgebra.ext (inf_bSup_distrib p.toSemiconcept q.toSemiconcept s.toSemiconcept)
  inf_bSup_self p q := ComplexAlgebra.ext (inf_bSup_self p.toSemiconcept q.toSemiconcept)
  neg_neg_inf p q := ComplexAlgebra.ext (neg_neg_inf p.toSemiconcept q.toSemiconcept)
  inf_neg_self p := ComplexAlgebra.ext (inf_neg_self p.toSemiconcept)
  neg_bot := ComplexAlgebra.ext (neg_bot (D := Semiconcept G M I))
  neg_top := ComplexAlgebra.ext (neg_top (D := Semiconcept G M I))
  sup_self_sup p q := ComplexAlgebra.ext (sup_self_sup p.toSemiconcept q.toSemiconcept)
  sup_comm p q := ComplexAlgebra.ext (sup_comm p.toSemiconcept q.toSemiconcept)
  sup_assoc p q s := ComplexAlgebra.ext (sup_assoc p.toSemiconcept q.toSemiconcept s.toSemiconcept)
  opp_sup_self p := ComplexAlgebra.ext (opp_sup_self p.toSemiconcept)
  sup_inf_self p q := ComplexAlgebra.ext (sup_inf_self p.toSemiconcept q.toSemiconcept)
  sup_bInf_distrib p q s :=
    ComplexAlgebra.ext (sup_bInf_distrib p.toSemiconcept q.toSemiconcept s.toSemiconcept)
  sup_bInf_self p q := ComplexAlgebra.ext (sup_bInf_self p.toSemiconcept q.toSemiconcept)
  opp_opp_sup p q := ComplexAlgebra.ext (opp_opp_sup p.toSemiconcept q.toSemiconcept)
  sup_opp_self p := ComplexAlgebra.ext (sup_opp_self p.toSemiconcept)
  opp_top := ComplexAlgebra.ext (opp_top (D := Semiconcept G M I))
  opp_bot := ComplexAlgebra.ext (opp_bot (D := Semiconcept G M I))
  inf_self_sup_self p := ComplexAlgebra.ext (inf_self_sup_self p.toSemiconcept)

@[simp, grind =] theorem toSemiconcept_inf (p q : ComplexAlgebra I R S) :
    (p ⊓ q).toSemiconcept = p.toSemiconcept ⊓ q.toSemiconcept := rfl

@[simp, grind =] theorem toSemiconcept_sup (p q : ComplexAlgebra I R S) :
    (p ⊔ q).toSemiconcept = p.toSemiconcept ⊔ q.toSemiconcept := rfl

@[simp, grind =] theorem toSemiconcept_neg (p : ComplexAlgebra I R S) :
    (neg p).toSemiconcept = neg p.toSemiconcept := rfl

@[simp, grind =] theorem toSemiconcept_opp (p : ComplexAlgebra I R S) :
    (opp p).toSemiconcept = opp p.toSemiconcept := rfl

@[simp, grind =] theorem toSemiconcept_top :
    (⊤ : ComplexAlgebra I R S).toSemiconcept = (⊤ : Semiconcept G M I) := rfl

@[simp, grind =] theorem toSemiconcept_bot :
    (⊥ : ComplexAlgebra I R S).toSemiconcept = (⊥ : Semiconcept G M I) := rfl

@[simp, grind =] theorem inf_extent (p q : ComplexAlgebra I R S) :
    (p ⊓ q).extent = p.extent ∩ q.extent := rfl

@[simp, grind =] theorem inf_intent (p q : ComplexAlgebra I R S) :
    (p ⊓ q).intent = upperPolar I (p.extent ∩ q.extent) := rfl

@[simp, grind =] theorem sup_extent (p q : ComplexAlgebra I R S) :
    (p ⊔ q).extent = lowerPolar I (p.intent ∩ q.intent) := rfl

@[simp, grind =] theorem sup_intent (p q : ComplexAlgebra I R S) :
    (p ⊔ q).intent = p.intent ∩ q.intent := rfl

@[simp, grind =] theorem neg_extent (p : ComplexAlgebra I R S) :
    (neg p).extent = p.extentᶜ := rfl

@[simp, grind =] theorem neg_intent (p : ComplexAlgebra I R S) :
    (neg p).intent = upperPolar I p.extentᶜ := rfl

@[simp, grind =] theorem opp_extent (p : ComplexAlgebra I R S) :
    (opp p).extent = lowerPolar I p.intentᶜ := rfl

@[simp, grind =] theorem opp_intent (p : ComplexAlgebra I R S) :
    (opp p).intent = p.intentᶜ := rfl

@[simp, grind =] theorem top_extent : (⊤ : ComplexAlgebra I R S).extent = Set.univ := rfl

@[simp, grind =] theorem top_intent : (⊤ : ComplexAlgebra I R S).intent = ∅ := rfl

@[simp, grind =] theorem bot_extent : (⊥ : ComplexAlgebra I R S).extent = ∅ := rfl

@[simp, grind =] theorem bot_intent : (⊥ : ComplexAlgebra I R S).intent = Set.univ := rfl

/-- Characterization of `⊑` on `ComplexAlgebra I R S` via extent and intent inclusion. -/
@[simp, grind =] theorem dbaLE_iff (p q : ComplexAlgebra I R S) :
    p ⊑ q ↔ p.extent ⊆ q.extent ∧ q.intent ⊆ p.intent := by
  rw [dbaLE_def, extent_def, intent_def, extent_def, intent_def, ← Semiconcept.dbaLE_iff,
    Order.DoubleBooleanAlgebra.dbaLE_def]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨congrArg toSemiconcept h1, congrArg toSemiconcept h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨ComplexAlgebra.ext h1, ComplexAlgebra.ext h2⟩

/-- `toSemiconcept` preserves and reflects `⊑`. -/
theorem toSemiconcept_dbaLE_iff (p q : ComplexAlgebra I R S) :
    p.toSemiconcept ⊑ q.toSemiconcept ↔ p ⊑ q := by
  rw [Semiconcept.dbaLE_iff, dbaLE_iff, extent_def, intent_def, extent_def, intent_def]

instance instIsPure : IsPure (ComplexAlgebra I R S) where
  inf_self_or_sup_self p := by
    rcases IsPure.inf_self_or_sup_self p.toSemiconcept with h | h
    · exact Or.inl (ComplexAlgebra.ext h)
    · exact Or.inr (ComplexAlgebra.ext h)

instance instDoubleBooleanOperators : DoubleBooleanOperators (ComplexAlgebra I R S) :=
  let _ : DoubleBooleanOperators (Semiconcept G M I) := complexOperators I R S
  { opI p := ⟨opI p.toSemiconcept⟩
    opC p := ⟨opC p.toSemiconcept⟩
    opI_mono _ _ h :=
      (toSemiconcept_dbaLE_iff _ _).mp (opI_mono ((toSemiconcept_dbaLE_iff _ _).mpr h))
    opC_mono _ _ h :=
      (toSemiconcept_dbaLE_iff _ _).mp (opC_mono ((toSemiconcept_dbaLE_iff _ _).mpr h))
    opI_inf p q := ComplexAlgebra.ext (opI_inf p.toSemiconcept q.toSemiconcept)
    opC_sup p q := ComplexAlgebra.ext (opC_sup p.toSemiconcept q.toSemiconcept)
    opI_neg_bot := ComplexAlgebra.ext opI_neg_bot
    opC_opp_top := ComplexAlgebra.ext opC_opp_top
    opI_inf_self p := ComplexAlgebra.ext (opI_inf_self p.toSemiconcept)
    opC_sup_self p := ComplexAlgebra.ext (opC_sup_self p.toSemiconcept) }

@[simp, grind =] theorem toSemiconcept_opI (p : ComplexAlgebra I R S) :
    (opI p).toSemiconcept = complexOpI I R p.toSemiconcept := rfl

@[simp, grind =] theorem toSemiconcept_opC (p : ComplexAlgebra I R S) :
    (opC p).toSemiconcept = complexOpC I S p.toSemiconcept := rfl

@[simp, grind =] theorem opI_extent (p : ComplexAlgebra I R S) :
    (opI p).extent = lowerApprox R p.extent := by
  rw [extent_def, toSemiconcept_opI, complexOpI_extent, extent_def]

@[simp, grind =] theorem opI_intent (p : ComplexAlgebra I R S) :
    (opI p).intent = upperPolar I (lowerApprox R p.extent) := by
  rw [intent_def, toSemiconcept_opI, complexOpI_intent, extent_def]

@[simp, grind =] theorem opC_extent (p : ComplexAlgebra I R S) :
    (opC p).extent = lowerPolar I (lowerApprox S p.intent) := by
  rw [extent_def, toSemiconcept_opC, complexOpC_extent, intent_def]

@[simp, grind =] theorem opC_intent (p : ComplexAlgebra I R S) :
    (opC p).intent = lowerApprox S p.intent := by
  rw [intent_def, toSemiconcept_opC, complexOpC_intent, intent_def]

@[simp, grind =] theorem toSemiconcept_dualI (p : ComplexAlgebra I R S) :
    (dualI p).toSemiconcept = @dualI _ _ (complexOperators I R S) p.toSemiconcept := by
  rw [dualI_def]
  rfl

@[simp, grind =] theorem toSemiconcept_dualC (p : ComplexAlgebra I R S) :
    (dualC p).toSemiconcept = @dualC _ _ (complexOperators I R S) p.toSemiconcept := by
  rw [dualC_def]
  rfl

@[simp, grind =] theorem dualI_extent (p : ComplexAlgebra I R S) :
    (dualI p).extent = upperApprox R p.extent := by
  rw [extent_def, toSemiconcept_dualI, complexOperators_dualI, extent_def]

@[simp, grind =] theorem dualI_intent (p : ComplexAlgebra I R S) :
    (dualI p).intent = upperPolar I (upperApprox R p.extent) := by
  rw [intent_def, toSemiconcept_dualI, complexOperators_dualI, extent_def]

@[simp, grind =] theorem dualC_extent (p : ComplexAlgebra I R S) :
    (dualC p).extent = lowerPolar I (upperApprox S p.intent) := by
  rw [extent_def, toSemiconcept_dualC, complexOperators_dualC, intent_def]

@[simp, grind =] theorem dualC_intent (p : ComplexAlgebra I R S) :
    (dualC p).intent = upperApprox S p.intent := by
  rw [intent_def, toSemiconcept_dualC, complexOperators_dualC, intent_def]

variable (I R S) in
/-- Canonical `DoubleBooleanIso` identifying `ComplexAlgebra I R S` with
`Concept.Semiconcept G M I`. -/
@[expose] def toSemiconceptIso : DoubleBooleanIso (ComplexAlgebra I R S) (Semiconcept G M I) where
  toFun := toSemiconcept
  invFun := ofSemiconcept I R S
  left_inv _ := rfl
  right_inv _ := rfl
  map_inf' _ _ := rfl
  map_sup' _ _ := rfl
  map_neg' _ := rfl
  map_opp' _ := rfl
  map_top' := rfl
  map_bot' := rfl

@[simp, grind =] theorem toSemiconceptIso_apply (p : ComplexAlgebra I R S) :
    toSemiconceptIso I R S p = p.toSemiconcept := rfl

@[simp, grind =] theorem toSemiconceptIso_symm_apply (s : Semiconcept G M I) :
    DoubleBooleanIso.symm (toSemiconceptIso I R S) s = ofSemiconcept I R S s := rfl

variable (I R S) in
/-- Canonical `DoubleBooleanOpIso` identifying `ComplexAlgebra I R S` with
`Concept.Semiconcept G M I` equipped with `complexOperators I R S`. -/
@[expose] def toSemiconceptOpIso :
    @DoubleBooleanOpIso (ComplexAlgebra I R S) (Semiconcept G M I)
      _ _ _ (complexOperators I R S) :=
  let _ : DoubleBooleanOperators (Semiconcept G M I) := complexOperators I R S
  { __ := toSemiconceptIso I R S
    map_opI' _ := rfl
    map_opC' _ := rfl }

@[simp, grind =] theorem toSemiconceptOpIso_apply (p : ComplexAlgebra I R S) :
    (toSemiconceptOpIso I R S) p = p.toSemiconcept := rfl

@[simp, grind =] theorem toSemiconceptOpIso_symm_apply (s : Semiconcept G M I) :
    @DoubleBooleanOpIso.symm _ _ _ _ _ (complexOperators I R S)
      (toSemiconceptOpIso I R S) s = ofSemiconcept I R S s := rfl

/-- Reflexive and transitive relations `R`, `S` yield a topological double Boolean algebra
`ComplexAlgebra I R S`. -/
instance instIsTopologicalDBA [Std.Refl R] [Std.Refl S] [IsTrans G R] [IsTrans M S] :
    IsTopologicalDBA (ComplexAlgebra I R S) := by
  have htop := isTopologicalDBA_complexOperators I R S
  refine ⟨fun p ↦ ?_, fun p ↦ ?_, fun p ↦ ?_, fun p ↦ ?_⟩
  · exact (toSemiconcept_dbaLE_iff _ _).mp
      (@IsTopologicalDBA.opI_dbaLE _ _ (complexOperators I R S) htop p.toSemiconcept)
  · exact (toSemiconcept_dbaLE_iff _ _).mp
      (@IsTopologicalDBA.dbaLE_opC _ _ (complexOperators I R S) htop p.toSemiconcept)
  · exact ComplexAlgebra.ext
      (@IsTopologicalDBA.opI_opI _ _ (complexOperators I R S) htop p.toSemiconcept)
  · exact ComplexAlgebra.ext
      (@IsTopologicalDBA.opC_opC _ _ (complexOperators I R S) htop p.toSemiconcept)

/-- Explicit alias for `ComplexAlgebra.instIsTopologicalDBA`. -/
theorem isTopologicalDBA (I : G → M → Prop) (R : G → G → Prop) (S : M → M → Prop)
    [Std.Refl R] [Std.Refl S] [IsTrans G R] [IsTrans M S] :
    IsTopologicalDBA (ComplexAlgebra I R S) :=
  instIsTopologicalDBA

end Basic

end ComplexAlgebra

/-! ### 3. Canonical relations and representation theorems -/

section CanonicalRelations

variable {D : Type*} [DoubleBooleanAlgebra D] [DoubleBooleanOperators D]

/-- Canonical object accessibility relation on `PrimaryFilter D`:
$u \mathrel{R_{\mathbf{D}}} u_1 \iff \forall a \in D,\, a \in u_1 \to \mathbf{I}^d(a) \in u$. -/
def canonicalObjRel (u u₁ : PrimaryFilter D) : Prop :=
  ∀ a : D, a ∈ u₁ → dualI a ∈ u

/-- Definitional unfolding of `canonicalObjRel`. -/
theorem canonicalObjRel_def (u u₁ : PrimaryFilter D) :
    canonicalObjRel u u₁ ↔ ∀ a : D, a ∈ u₁ → dualI a ∈ u := Iff.rfl

/-- Canonical property accessibility relation on `PrimaryIdeal D`:
$v \mathrel{S_{\mathbf{D}}} v_1 \iff \forall a \in D,\, a \in v_1 \to \mathbf{C}^d(a) \in v$. -/
def canonicalPropRel (v v₁ : PrimaryIdeal D) : Prop :=
  ∀ a : D, a ∈ v₁ → dualC a ∈ v

/-- Definitional unfolding of `canonicalPropRel`. -/
theorem canonicalPropRel_def (v v₁ : PrimaryIdeal D) :
    canonicalPropRel v v₁ ↔ ∀ a : D, a ∈ v₁ → dualC a ∈ v := Iff.rfl

/-- Box-characterization of `canonicalObjRel`:
$u \mathrel{R_{\mathbf{D}}} u_1 \iff \forall a \in D,\, \mathbf{I}(a) \in u \to a \in u_1$. -/
theorem canonicalObjRel_iff (u u₁ : PrimaryFilter D) :
    canonicalObjRel u u₁ ↔ ∀ a : D, opI a ∈ u → a ∈ u₁ := by
  rw [canonicalObjRel_def]
  constructor
  · intro h a ha
    by_contra hna
    have hneg : neg a ∈ u₁ := u₁.neg_mem_iff.mpr hna
    have hdual : dualI (neg a) ∈ u := h (neg a) hneg
    rw [dualI_neg, u.neg_mem_iff] at hdual
    exact hdual ha
  · intro h a ha
    by_contra hnd
    have hneg : neg (dualI a) ∈ u := u.neg_mem_iff.mpr hnd
    rw [← opI_neg] at hneg
    have hna : neg a ∈ u₁ := h (neg a) hneg
    exact (u₁.neg_mem_iff.mp hna) ha

/-- Box-characterization of `canonicalPropRel`:
$v \mathrel{S_{\mathbf{D}}} v_1 \iff \forall a \in D,\, \mathbf{C}(a) \in v \to a \in v_1$. -/
theorem canonicalPropRel_iff (v v₁ : PrimaryIdeal D) :
    canonicalPropRel v v₁ ↔ ∀ a : D, opC a ∈ v → a ∈ v₁ := by
  rw [canonicalPropRel_def]
  constructor
  · intro h a ha
    by_contra hna
    have hopp : opp a ∈ v₁ := v₁.opp_mem_iff.mpr hna
    have hdual : dualC (opp a) ∈ v := h (opp a) hopp
    rw [dualC_opp, v.opp_mem_iff] at hdual
    exact hdual ha
  · intro h a ha
    by_contra hnd
    have hopp : opp (dualC a) ∈ v := v.opp_mem_iff.mpr hnd
    rw [← opC_opp] at hopp
    have hna : opp a ∈ v₁ := h (opp a) hopp
    exact (v₁.opp_mem_iff.mp hna) ha

/-- Upper approximation of a basic filter set under `canonicalObjRel`:
$\overline{R_{\mathbf{D}}}(F_a) = F_{\mathbf{I}^d(a)}$. -/
theorem upperApprox_canonicalObjRel_basicSet (a : D) :
    upperApprox (canonicalObjRel (D := D)) (PrimaryFilter.basicSet a) =
      PrimaryFilter.basicSet (dualI a) := by
  ext u
  simp only [mem_upperApprox, PrimaryFilter.mem_basicSet]
  refine ⟨fun ⟨u₁, hu, ha⟩ ↦ (canonicalObjRel_def u u₁).mp hu a ha, fun hda ↦ ?_⟩
  let F₀ : Filter D :=
    { carrier := { x : D | opI x ∈ u }
      nonempty' := ⟨neg ⊥, show opI (neg (⊥ : D)) ∈ u by
        rw [opI_neg_bot]; exact u.neg_bot_mem⟩
      inf_mem' {x y} hx hy := by
        change opI (x ⊓ y) ∈ u
        rw [opI_inf, u.inf_mem_iff]
        exact ⟨hx, hy⟩
      mem_of_dbaLE' {x y} hxy hx := u.mem_of_dbaLE (opI_mono hxy) hx }
  let F₁ : Filter D := Filter.generate (insert a (F₀ : Set D))
  have hF₁ : F₁.IsProper := by
    rw [Filter.isProper_iff_bot_notMem]
    intro hbot
    rcases Filter.mem_generate_insert_iff.mp hbot with ⟨f, hf, hle⟩
    have hfa : f ⊓ a = ⊥ := by
      have h1 := hle.1
      rw [inf_bot, inf_idem_inf] at h1
      exact h1.symm
    have hff : f ⊓ f ⊑ neg a := inf_eq_bot_imp_infPart_dbaLE_neg hfa
    have hop : opI f ⊑ opI (neg a) := by
      rw [← opI_inf_self f]
      exact opI_mono hff
    have hna : opI (neg a) ∈ u := u.mem_of_dbaLE hop hf
    rw [opI_neg, u.neg_mem_iff] at hna
    exact hna hda
  obtain ⟨u₁, hle⟩ := hF₁.exists_le_primaryFilter
  refine ⟨u₁, (canonicalObjRel_iff u u₁).mpr fun x hx ↦ ?_,
    hle (Filter.subset_generate _ (Set.mem_insert a _))⟩
  exact hle (Filter.subset_generate _ (Set.mem_insert_of_mem a hx))

/-- Lower approximation of a basic filter set under `canonicalObjRel`:
$\underline{R_{\mathbf{D}}}(F_a) = F_{\mathbf{I}(a)}$. -/
theorem lowerApprox_canonicalObjRel_basicSet (a : D) :
    lowerApprox (canonicalObjRel (D := D)) (PrimaryFilter.basicSet a) =
      PrimaryFilter.basicSet (opI a) := by
  rw [lowerApprox_eq_compl_upperApprox_compl, PrimaryFilter.basicSet_compl,
    upperApprox_canonicalObjRel_basicSet, PrimaryFilter.basicSet_compl, neg_dualI_neg]

/-- Upper approximation of a basic ideal set under `canonicalPropRel`:
$\overline{S_{\mathbf{D}}}(I_a) = I_{\mathbf{C}^d(a)}$. -/
theorem upperApprox_canonicalPropRel_basicSet (a : D) :
    upperApprox (canonicalPropRel (D := D)) (PrimaryIdeal.basicSet a) =
      PrimaryIdeal.basicSet (dualC a) := by
  ext v
  simp only [mem_upperApprox, PrimaryIdeal.mem_basicSet]
  refine ⟨fun ⟨v₁, hv, ha⟩ ↦ (canonicalPropRel_def v v₁).mp hv a ha, fun hdc ↦ ?_⟩
  let I₀ : Ideal D :=
    { carrier := { x : D | opC x ∈ v }
      nonempty' := ⟨opp ⊤, show opC (opp (⊤ : D)) ∈ v by
        rw [opC_opp_top]; exact v.opp_top_mem⟩
      sup_mem' {x y} hx hy := by
        change opC (x ⊔ y) ∈ v
        rw [opC_sup, v.sup_mem_iff]
        exact ⟨hx, hy⟩
      mem_of_dbaLE' {x y} hxy hy := v.mem_of_dbaLE (opC_mono hxy) hy }
  let I₁ : Ideal D := Ideal.generate (insert a (I₀ : Set D))
  have hI₁ : I₁.IsProper := by
    rw [Ideal.isProper_iff_top_notMem]
    intro htop
    rcases Ideal.mem_generate_insert_iff.mp htop with ⟨j, hj, hle⟩
    have hja : j ⊔ a = ⊤ := by
      have h2 := hle.2
      rw [top_sup, sup_idem_sup] at h2
      exact h2.symm
    have hopp : opp a ⊑ j ⊔ j := sup_eq_top_imp_opp_dbaLE_supPart hja
    have hop : opC (opp a) ⊑ opC j := by
      rw [← opC_sup_self j]
      exact opC_mono hopp
    have hna : opC (opp a) ∈ v := v.mem_of_dbaLE hop hj
    rw [opC_opp, v.opp_mem_iff] at hna
    exact hna hdc
  obtain ⟨v₁, hle⟩ := hI₁.exists_le_primaryIdeal
  refine ⟨v₁, (canonicalPropRel_iff v v₁).mpr fun x hx ↦ ?_,
    hle (Ideal.subset_generate _ (Set.mem_insert a _))⟩
  exact hle (Ideal.subset_generate _ (Set.mem_insert_of_mem a hx))

/-- Lower approximation of a basic ideal set under `canonicalPropRel`:
$\underline{S_{\mathbf{D}}}(I_a) = I_{\mathbf{C}(a)}$. -/
theorem lowerApprox_canonicalPropRel_basicSet (a : D) :
    lowerApprox (canonicalPropRel (D := D)) (PrimaryIdeal.basicSet a) =
      PrimaryIdeal.basicSet (opC a) := by
  rw [lowerApprox_eq_compl_upperApprox_compl, PrimaryIdeal.basicSet_compl,
    upperApprox_canonicalPropRel_basicSet, PrimaryIdeal.basicSet_compl, opp_dualC_opp]

section PureRepresentation

variable [IsPure D]

variable (D) in
/-- Canonical operator-preserving homomorphism from a pure double Boolean algebra with operators
`D` into the complex algebra
`ComplexAlgebra (standardRel (D := D)) (canonicalObjRel (D := D)) (canonicalPropRel (D := D))`. -/
@[expose] def canonicalOpHom :
    DoubleBooleanOpHom D
      (ComplexAlgebra (standardRel (D := D)) (canonicalObjRel (D := D))
        (canonicalPropRel (D := D))) where
  toFun x := ⟨standardSemiconceptHom D x⟩
  map_inf' x y := by
    apply ComplexAlgebra.ext
    exact (standardSemiconceptHom D).map_inf x y
  map_sup' x y := by
    apply ComplexAlgebra.ext
    exact (standardSemiconceptHom D).map_sup x y
  map_neg' x := by
    apply ComplexAlgebra.ext
    exact (standardSemiconceptHom D).map_neg x
  map_opp' x := by
    apply ComplexAlgebra.ext
    exact (standardSemiconceptHom D).map_opp x
  map_top' := ComplexAlgebra.ext (standardSemiconceptHom D).map_top
  map_bot' := ComplexAlgebra.ext (standardSemiconceptHom D).map_bot
  map_opI' x := by
    apply ComplexAlgebra.ext'
    · rw [ComplexAlgebra.extent_def, ComplexAlgebra.opI_extent, ComplexAlgebra.extent_def]
      dsimp only
      rw [standardSemiconceptHom_extent, standardSemiconceptHom_extent,
        lowerApprox_canonicalObjRel_basicSet]
    · rw [ComplexAlgebra.intent_def, ComplexAlgebra.opI_intent, ComplexAlgebra.extent_def]
      dsimp only
      rw [standardSemiconceptHom_intent, standardSemiconceptHom_extent,
        lowerApprox_canonicalObjRel_basicSet, PrimaryFilter.upperPolar_basicSet,
        opI_idem_inf, PrimaryIdeal.basicSet_supPart]
  map_opC' x := by
    apply ComplexAlgebra.ext'
    · rw [ComplexAlgebra.extent_def, ComplexAlgebra.opC_extent, ComplexAlgebra.intent_def]
      dsimp only
      rw [standardSemiconceptHom_extent, standardSemiconceptHom_intent,
        lowerApprox_canonicalPropRel_basicSet, PrimaryIdeal.lowerPolar_basicSet,
        opC_idem_sup, PrimaryFilter.basicSet_infPart]
    · rw [ComplexAlgebra.intent_def, ComplexAlgebra.opC_intent, ComplexAlgebra.intent_def]
      dsimp only
      rw [standardSemiconceptHom_intent, standardSemiconceptHom_intent,
        lowerApprox_canonicalPropRel_basicSet]

/-- Evaluation of `canonicalOpHom D` on `x : D`. -/
theorem canonicalOpHom_apply (x : D) :
    canonicalOpHom D x = ⟨standardSemiconceptHom D x⟩ := rfl

@[simp, grind =] theorem canonicalOpHom_extent (x : D) :
    (canonicalOpHom D x).extent = PrimaryFilter.basicSet x := by
  rw [ComplexAlgebra.extent_def, canonicalOpHom_apply, standardSemiconceptHom_extent]

@[simp, grind =] theorem canonicalOpHom_intent (x : D) :
    (canonicalOpHom D x).intent = PrimaryIdeal.basicSet x := by
  rw [ComplexAlgebra.intent_def, canonicalOpHom_apply, standardSemiconceptHom_intent]

/-- `canonicalOpHom D` is quasi-injective for every pure double Boolean algebra with operators
`D`. -/
theorem canonicalOpHom_isQuasiInjective :
    (canonicalOpHom D).toDoubleBooleanHom.IsQuasiInjective := by
  intro x y
  rw [standardSemiconceptHom_isQuasiInjective x y, Semiconcept.dbaLE_iff,
    ComplexAlgebra.dbaLE_iff]
  simp only [standardSemiconceptHom_extent, standardSemiconceptHom_intent,
    DoubleBooleanOpHom.coe_toDoubleBooleanHom, canonicalOpHom_extent, canonicalOpHom_intent]

/-- **Jónsson–Tarski / Balbiani Representation Theorem for Pure DBAOs**: `canonicalOpHom D`
injectively embeds every pure double Boolean algebra with operators `D` into the complex algebra
`ComplexAlgebra (standardRel (D := D)) (canonicalObjRel (D := D)) (canonicalPropRel (D := D))`. -/
theorem canonicalOpHom_injective : Function.Injective (canonicalOpHom D) :=
  DoubleBooleanHom.injective_of_isQuasiInjective canonicalOpHom_isQuasiInjective

end PureRepresentation

section TopologicalCanonical

variable [IsTopologicalDBA D]

/-- For a topological double Boolean algebra `D`, `canonicalObjRel` is reflexive. -/
instance instReflCanonicalObjRel : Std.Refl (canonicalObjRel (D := D)) where
  refl u := (canonicalObjRel_iff u u).mpr fun a ha ↦ u.mem_of_dbaLE (opI_dbaLE a) ha

/-- For a topological double Boolean algebra `D`, `canonicalPropRel` is reflexive. -/
instance instReflCanonicalPropRel : Std.Refl (canonicalPropRel (D := D)) where
  refl v := (canonicalPropRel_iff v v).mpr fun a ha ↦ v.mem_of_dbaLE (dbaLE_opC a) ha

/-- For a topological double Boolean algebra `D`, `canonicalObjRel` is transitive. -/
instance instIsTransCanonicalObjRel : IsTrans (PrimaryFilter D) (canonicalObjRel (D := D)) where
  trans u₁ u₂ u₃ h12 h23 := by
    rw [canonicalObjRel_def] at h12 h23 ⊢
    intro a ha
    have hdual : dualI (dualI a) ∈ u₁ := h12 (dualI a) (h23 a ha)
    rwa [dualI_dualI] at hdual

/-- For a topological double Boolean algebra `D`, `canonicalPropRel` is transitive. -/
instance instIsTransCanonicalPropRel : IsTrans (PrimaryIdeal D) (canonicalPropRel (D := D)) where
  trans v₁ v₂ v₃ h12 h23 := by
    rw [canonicalPropRel_def] at h12 h23 ⊢
    intro a ha
    have hdual : dualC (dualC a) ∈ v₁ := h12 (dualC a) (h23 a ha)
    rwa [dualC_dualC] at hdual

/-- Elementwise reflexivity of `canonicalObjRel` for a topological DBA `D`. -/
theorem refl_canonicalObjRel : ∀ u : PrimaryFilter D, canonicalObjRel u u :=
  instReflCanonicalObjRel.refl

/-- Elementwise reflexivity of `canonicalPropRel` for a topological DBA `D`. -/
theorem refl_canonicalPropRel : ∀ v : PrimaryIdeal D, canonicalPropRel v v :=
  instReflCanonicalPropRel.refl

/-- Elementwise transitivity of `canonicalObjRel` for a topological DBA `D`. -/
theorem trans_canonicalObjRel :
    ∀ u₁ u₂ u₃ : PrimaryFilter D,
      canonicalObjRel u₁ u₂ → canonicalObjRel u₂ u₃ → canonicalObjRel u₁ u₃ :=
  instIsTransCanonicalObjRel.trans

/-- Elementwise transitivity of `canonicalPropRel` for a topological DBA `D`. -/
theorem trans_canonicalPropRel :
    ∀ v₁ v₂ v₃ : PrimaryIdeal D,
      canonicalPropRel v₁ v₂ → canonicalPropRel v₂ v₃ → canonicalPropRel v₁ v₃ :=
  instIsTransCanonicalPropRel.trans

variable (D) in
/-- The complex algebra of the canonical Kripke context of a topological DBA `D` is topological. -/
theorem isTopologicalDBA_complexAlgebra_canonical :
    IsTopologicalDBA
      (ComplexAlgebra (standardRel (D := D)) (canonicalObjRel (D := D))
        (canonicalPropRel (D := D))) :=
  ComplexAlgebra.instIsTopologicalDBA

variable (D) in
/-- **Topological DBA Representation Theorem**: every pure topological double Boolean algebra `D`
admits a quasi-injective and injective operator-preserving embedding `canonicalOpHom D` into the
topological complex algebra of its canonical Kripke context. -/
theorem canonical_topological_representation [IsPure D] :
    Function.Injective (canonicalOpHom D) ∧
      (canonicalOpHom D).toDoubleBooleanHom.IsQuasiInjective ∧
      Std.Refl (canonicalObjRel (D := D)) ∧
      Std.Refl (canonicalPropRel (D := D)) ∧
      IsTrans (PrimaryFilter D) (canonicalObjRel (D := D)) ∧
      IsTrans (PrimaryIdeal D) (canonicalPropRel (D := D)) ∧
      IsTopologicalDBA
        (ComplexAlgebra (standardRel (D := D)) (canonicalObjRel (D := D))
          (canonicalPropRel (D := D))) :=
  ⟨canonicalOpHom_injective, canonicalOpHom_isQuasiInjective,
    instReflCanonicalObjRel, instReflCanonicalPropRel,
    instIsTransCanonicalObjRel, instIsTransCanonicalPropRel,
    isTopologicalDBA_complexAlgebra_canonical D⟩

end TopologicalCanonical

section SymmetryCorrespondence

/-- Sufficient Brouwerian condition for symmetry of `canonicalObjRel`:
$\forall a \in D,\, a \sqcap a \sqsubseteq \mathbf{I}(\mathbf{I}^d(a))$. -/
theorem symm_canonicalObjRel_of (h : ∀ a : D, a ⊓ a ⊑ opI (dualI a)) :
    Std.Symm (canonicalObjRel (D := D)) where
  symm u u₁ hu := by
    rw [canonicalObjRel_def] at hu ⊢
    intro a ha
    have hop : opI (dualI a) ∈ u := u.mem_of_dbaLE (h a) (u.infPart_mem_iff.mpr ha)
    exact (canonicalObjRel_iff u u₁).mp hu (dualI a) hop

/-- Full correspondence between symmetry of `canonicalObjRel` and the Brouwerian
inequality $a \sqcap a \sqsubseteq \mathbf{I}(\mathbf{I}^d(a))$. -/
theorem symm_canonicalObjRel_iff :
    Std.Symm (canonicalObjRel (D := D)) ↔ ∀ a : D, a ⊓ a ⊑ opI (dualI a) := by
  refine ⟨fun hSymm a ↦ ?_, symm_canonicalObjRel_of⟩
  by_contra hnot
  let b := opI (dualI a)
  have hprop : (Filter.generate ({a ⊓ neg b} : Set D)).IsProper := by
    rw [Filter.isProper_iff_bot_notMem]
    intro hbot
    have hle := (Set.ext_iff.mp (Filter.generate_singleton (a ⊓ neg b)) ⊥).mp hbot
    have heq : a ⊓ neg b = ⊥ := by
      have h1 := hle.1
      rw [inf_bot, inf_self_idem, inf_idem_inf] at h1
      exact h1.symm
    have hle_b : a ⊓ a ⊑ b := by
      have h1 := inf_eq_bot_imp_infPart_dbaLE_neg heq
      simpa only [neg_neg_eq_inf_self, b, opI_idem_inf] using h1
    exact hnot hle_b
  obtain ⟨u, hu⟩ := hprop.exists_le_primaryFilter
  have hmem : a ⊓ neg b ∈ u := hu (Filter.subset_generate _ (Set.mem_singleton _))
  rw [u.inf_mem_iff, u.neg_mem_iff] at hmem
  have hnot_low :
      u ∉ lowerApprox (canonicalObjRel (D := D)) (PrimaryFilter.basicSet (dualI a)) := by
    rw [lowerApprox_canonicalObjRel_basicSet]
    exact hmem.2
  simp only [mem_lowerApprox, PrimaryFilter.mem_basicSet, not_forall] at hnot_low
  rcases hnot_low with ⟨u₁, hu₁, hnd⟩
  have hu₁' : canonicalObjRel u₁ u := hSymm.symm u u₁ hu₁
  exact hnd (hu₁' a hmem.1)

/-- Sufficient Brouwerian condition for symmetry of `canonicalPropRel`:
$\forall a \in D,\, \mathbf{C}(\mathbf{C}^d(a)) \sqsubseteq a \sqcup a$. -/
theorem symm_canonicalPropRel_of (h : ∀ a : D, opC (dualC a) ⊑ a ⊔ a) :
    Std.Symm (canonicalPropRel (D := D)) where
  symm v v₁ hv := by
    rw [canonicalPropRel_def] at hv ⊢
    intro a ha
    have hop : opC (dualC a) ∈ v := v.mem_of_dbaLE (h a) (v.supPart_mem_iff.mpr ha)
    exact (canonicalPropRel_iff v v₁).mp hv (dualC a) hop

/-- Full correspondence between symmetry of `canonicalPropRel` and the Brouwerian
inequality $\mathbf{C}(\mathbf{C}^d(a)) \sqsubseteq a \sqcup a$. -/
theorem symm_canonicalPropRel_iff :
    Std.Symm (canonicalPropRel (D := D)) ↔ ∀ a : D, opC (dualC a) ⊑ a ⊔ a := by
  refine ⟨fun hSymm a ↦ ?_, symm_canonicalPropRel_of⟩
  by_contra hnot
  let b := opC (dualC a)
  have hprop : (Ideal.generate ({opp b ⊔ a} : Set D)).IsProper := by
    rw [Ideal.isProper_iff_top_notMem]
    intro htop
    have hle := (Set.ext_iff.mp (Ideal.generate_singleton (opp b ⊔ a)) ⊤).mp htop
    have heq : a ⊔ opp b = ⊤ := by
      have h2 := hle.2
      rw [top_sup, sup_idem_sup, sup_idem_sup, sup_comm] at h2
      exact h2.symm
    have hle_b : b ⊑ a ⊔ a := by
      have h1 := sup_eq_top_imp_opp_dbaLE_supPart heq
      simpa only [opp_opp_eq_sup_self, b, opC_idem_sup] using h1
    exact hnot hle_b
  obtain ⟨v, hv⟩ := hprop.exists_le_primaryIdeal
  have hmem : opp b ⊔ a ∈ v := hv (Ideal.subset_generate _ (Set.mem_singleton _))
  rw [v.sup_mem_iff, v.opp_mem_iff] at hmem
  have hnot_low :
      v ∉ lowerApprox (canonicalPropRel (D := D)) (PrimaryIdeal.basicSet (dualC a)) := by
    rw [lowerApprox_canonicalPropRel_basicSet]
    exact hmem.1
  simp only [mem_lowerApprox, PrimaryIdeal.mem_basicSet, not_forall] at hnot_low
  rcases hnot_low with ⟨v₁, hv₁, hnd⟩
  have hv₁' : canonicalPropRel v₁ v := hSymm.symm v v₁ hv₁
  exact hnd (hv₁' a hmem.2)

end SymmetryCorrespondence

end CanonicalRelations

/-! ### 4. Concrete non-trivial finite topological witness -/

section FiniteWitness

/-- Explicit non-Boolean context incidence relation on `Fin 2`: $I(g, m) \iff m = 0$. -/
@[expose] def finTwoRel (_g m : Fin 2) : Prop := m = 0

/-- Definitional unfolding of `finTwoRel`. -/
theorem finTwoRel_iff (g m : Fin 2) : finTwoRel g m ↔ m = 0 := Iff.rfl

/-- Preorder `(≤)` on `Fin 2`. -/
abbrev finTwoLe (a b : Fin 2) : Prop := a ≤ b

/-- The preorder `(≤)` on `Fin 2` is reflexive. -/
theorem refl_finTwoLe : Std.Refl finTwoLe := ⟨fun _ ↦ le_rfl⟩

/-- The preorder `(≤)` on `Fin 2` is transitive. -/
theorem trans_finTwoLe : IsTrans (Fin 2) finTwoLe := ⟨fun _ _ _ h12 h23 ↦ h12.trans h23⟩

/-- The preorder `(≤)` on `Fin 2` is not symmetric since `0 ≤ 1` but `¬ (1 ≤ 0)`. -/
theorem not_symm_finTwoLe : ¬ Std.Symm finTwoLe := by
  intro hSymm
  have h10 : (1 : Fin 2) ≤ 0 := hSymm.symm (0 : Fin 2) (1 : Fin 2) (by decide)
  exact absurd h10 (by decide)

/-- The complex algebra `ComplexAlgebra finTwoRel finTwoLe finTwoLe` is a nontrivial, non-Boolean
($\top \sqcap \top \ne \top$), pure topological double Boolean algebra whose interior and closure
operators are both distinct from the identity. -/
theorem finTwo_complexAlgebra_witness :
    let K := ComplexAlgebra finTwoRel finTwoLe finTwoLe
    Nontrivial K ∧
      IsPure K ∧
      IsTopologicalDBA K ∧
      (⊤ : K) ⊓ ⊤ ≠ ⊤ ∧
      (∃ x : K, opI x ≠ x) ∧
      (∃ x : K, opC x ≠ x) := by
  intro K
  have htop_ne_bot : (⊤ : K) ≠ ⊥ := fun h ↦ by
    have he := congrArg ComplexAlgebra.extent h
    dsimp only [K] at he
    rw [ComplexAlgebra.top_extent, ComplexAlgebra.bot_extent] at he
    have h0 : (0 : Fin 2) ∈ (∅ : Set (Fin 2)) := he ▸ Set.mem_univ 0
    exact h0
  have htop_inf : (⊤ : K) ⊓ ⊤ ≠ ⊤ := fun h ↦ by
    have hi := congrArg ComplexAlgebra.intent h
    dsimp only [K] at hi
    rw [ComplexAlgebra.inf_intent, ComplexAlgebra.top_extent,
      ComplexAlgebra.top_intent, Set.univ_inter] at hi
    have h0 : (0 : Fin 2) ∈ (∅ : Set (Fin 2)) := by
      rw [← hi, _root_.mem_upperPolar_iff]
      intro _ _
      rfl
    exact h0
  let x₀ : K := ComplexAlgebra.ofSemiconcept finTwoRel finTwoLe finTwoLe
    (Semiconcept.ofObj finTwoRel 0)
  have hx₀ : opI x₀ ≠ x₀ := fun h ↦ by
    have he := congrArg ComplexAlgebra.extent h
    have hmem : (0 : Fin 2) ∈ (opI x₀).extent := by
      rw [he, ComplexAlgebra.extent_def, ComplexAlgebra.toSemiconcept_ofSemiconcept,
        Semiconcept.ofObj_extent]
      exact Set.mem_singleton 0
    rw [ComplexAlgebra.opI_extent, mem_lowerApprox] at hmem
    have h1 : (1 : Fin 2) ∈ x₀.extent := hmem 1 (by decide)
    rw [ComplexAlgebra.extent_def, ComplexAlgebra.toSemiconcept_ofSemiconcept,
      Semiconcept.ofObj_extent] at h1
    exact absurd (Set.mem_singleton_iff.mp h1) (by decide)
  let x₁ : K := ComplexAlgebra.ofSemiconcept finTwoRel finTwoLe finTwoLe
    (Semiconcept.ofProp finTwoRel 0)
  have hx₁ : opC x₁ ≠ x₁ := fun h ↦ by
    have hi := congrArg ComplexAlgebra.intent h
    have hmem : (0 : Fin 2) ∈ (opC x₁).intent := by
      rw [hi, ComplexAlgebra.intent_def, ComplexAlgebra.toSemiconcept_ofSemiconcept,
        Semiconcept.ofProp_intent]
      exact Set.mem_singleton 0
    rw [ComplexAlgebra.opC_intent, mem_lowerApprox] at hmem
    have h1 : (1 : Fin 2) ∈ x₁.intent := hmem 1 (by decide)
    rw [ComplexAlgebra.intent_def, ComplexAlgebra.toSemiconcept_ofSemiconcept,
      Semiconcept.ofProp_intent] at h1
    exact absurd (Set.mem_singleton_iff.mp h1) (by decide)
  exact ⟨⟨⟨⊤, ⊥, htop_ne_bot⟩⟩, inferInstance,
    @ComplexAlgebra.isTopologicalDBA (Fin 2) (Fin 2) finTwoRel finTwoLe finTwoLe
      refl_finTwoLe refl_finTwoLe trans_finTwoLe trans_finTwoLe,
    htop_inf, ⟨x₀, hx₀⟩, ⟨x₁, hx₁⟩⟩

end FiniteWitness

end Order.DoubleBooleanAlgebra
