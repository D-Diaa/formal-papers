module

public import PaperLib.Order.DoubleBooleanAlgebra.KripkeContext

/-!
# Sahlqvist Correspondence and S5 Theory for Double Boolean Algebras

This module develops universe-polymorphic frame correspondence theorems for formal contexts,
Kripke contexts, complex double Boolean algebras (`ComplexAlgebra`), and S5 double Boolean algebras
with operators (`IsS5DBA`), together with the canonical S5 Kripke-context representation theorem
and concrete finite separation examples.

## Main declarations

- `semiconcept_top_inf_top_dbaLE_bot_sup_bot_iff`,
  `semiconcept_top_inf_top_eq_bot_sup_bot_iff`:
  universal formal context characterization in `Concept.Semiconcept G M I`.
- `IsS5DBA`, `inf_self_dbaLE_opI_dualI`, `opC_dualC_dbaLE_sup_self`,
  `opI_dualI_eq_dualI`, `opC_dualC_eq_dualC`, `dualI_opI_eq_opI`, `dualC_opC_eq_opC`,
  `IsTopologicalDBA.of_surjective`, `IsS5DBA.of_surjective`:
  S5 double Boolean algebras with operators, modal collapse identities, and surjective closure.
- `ComplexAlgebra.forall_opI_dbaLE_iff_refl`, `ComplexAlgebra.forall_dbaLE_opC_iff_refl`,
  `ComplexAlgebra.forall_opI_dbaLE_opI_opI_iff_trans`,
  `ComplexAlgebra.forall_opC_opC_dbaLE_opC_iff_trans`,
  `ComplexAlgebra.isTopologicalDBA_iff_refl_trans`,
  `ComplexAlgebra.forall_inf_self_dbaLE_opI_dualI_iff_symm`,
  `ComplexAlgebra.forall_opC_dualC_dbaLE_sup_self_iff_symm`,
  `ComplexAlgebra.forall_dualI_dbaLE_opI_dualI_iff_euclidean`,
  `ComplexAlgebra.forall_opC_dualC_dbaLE_dualC_iff_euclidean`,
  `ComplexAlgebra.isS5DBA_iff_refl_symm_trans`, `ComplexAlgebra.instIsS5DBA`:
  Sahlqvist frame correspondence on `ComplexAlgebra I R S` for reflexivity, transitivity,
  symmetry, Euclideanity, S4 (`IsTopologicalDBA`), and S5 (`IsS5DBA`).
- `instSymmCanonicalObjRel`, `instSymmCanonicalPropRel`, `isS5DBA_complexAlgebra_canonical`,
  `canonical_s5_representation`: canonical S5 Kripke-context representation for pure S5 DBAs.
- `not_isS5DBA_finTwo`, `finTwo_s5_witness`, `finTwo_topological_not_s5_witness`:
  concrete finite non-Boolean S5 and topological non-S5 separation examples on `Fin 2`.
-/

public section

namespace Order.DoubleBooleanAlgebra

open Concept PaperLib.RoughSet
open scoped DoubleBooleanAlgebra

/-! ### 1. Universal formal context correspondence -/

section UniversalContext

variable {G M : Type*}

/-- In the semiconcept algebra `Concept.Semiconcept G M I`, the inequality
$\top \sqcap \top \sqsubseteq \bot \sqcup \bot$ holds if and only if the incidence relation `I`
is universal. -/
theorem semiconcept_top_inf_top_dbaLE_bot_sup_bot_iff (I : G → M → Prop) :
    ((⊤ : Concept.Semiconcept G M I) ⊓ ⊤) ⊑ (⊥ ⊔ ⊥) ↔ ∀ g m, I g m := by
  rw [Semiconcept.dbaLE_iff]
  simp only [Semiconcept.inf_extent, Semiconcept.inf_intent, Semiconcept.sup_extent,
    Semiconcept.sup_intent, Semiconcept.top_extent, Semiconcept.bot_intent, Set.univ_inter]
  constructor
  · rintro ⟨hlower, _⟩ g m
    have hg : g ∈ lowerPolar I Set.univ := hlower (Set.mem_univ g)
    exact (_root_.mem_lowerPolar_iff.mp hg) (Set.mem_univ m)
  · intro h
    refine ⟨fun g _ ↦ _root_.mem_lowerPolar_iff.mpr fun m _ ↦ h g m,
      fun m _ ↦ _root_.mem_upperPolar_iff.mpr fun g _ ↦ h g m⟩

/-- In the semiconcept algebra `Concept.Semiconcept G M I`, the identity
$\top \sqcap \top = \bot \sqcup \bot$ holds if and only if the incidence relation `I` is
universal. -/
theorem semiconcept_top_inf_top_eq_bot_sup_bot_iff (I : G → M → Prop) :
    ((⊤ : Concept.Semiconcept G M I) ⊓ ⊤) = (⊥ ⊔ ⊥) ↔ ∀ g m, I g m := by
  constructor
  · intro h
    exact (semiconcept_top_inf_top_dbaLE_bot_sup_bot_iff I).mp (dbaLE_of_eq h).1
  · intro h
    have hle : ((⊤ : Concept.Semiconcept G M I) ⊓ ⊤) ⊑ (⊥ ⊔ ⊥) :=
      (semiconcept_top_inf_top_dbaLE_bot_sup_bot_iff I).mpr h
    have hge : ((⊥ : Concept.Semiconcept G M I) ⊔ ⊥) ⊑ (⊤ ⊓ ⊤) := by
      rw [Semiconcept.dbaLE_iff]
      simp only [Semiconcept.inf_extent, Semiconcept.inf_intent, Semiconcept.sup_extent,
        Semiconcept.sup_intent, Semiconcept.top_extent, Semiconcept.bot_intent, Set.univ_inter]
      exact ⟨Set.subset_univ _, Set.subset_univ _⟩
    exact IsContextual.le_antisymm hle hge

end UniversalContext

/-! ### 2. S5 double Boolean algebras with operators -/

/-- A topological double Boolean algebra with operators is **S5** if it additionally satisfies the
Euclidean axioms $\mathbf{I}^d(x) \sqsubseteq \mathbf{I}(\mathbf{I}^d(x))$ and
$\mathbf{C}(\mathbf{C}^d(x)) \sqsubseteq \mathbf{C}^d(x)$. -/
class IsS5DBA (D : Type*) [DoubleBooleanAlgebra D] [DoubleBooleanOperators D] : Prop
    extends IsTopologicalDBA D where
  /-- Interior Euclidean axiom: $\mathbf{I}^d(x) \sqsubseteq \mathbf{I}(\mathbf{I}^d(x))$. -/
  dualI_dbaLE_opI_dualI : ∀ x : D, dualI x ⊑ opI (dualI x)
  /-- Closure Euclidean axiom: $\mathbf{C}(\mathbf{C}^d(x)) \sqsubseteq \mathbf{C}^d(x)$. -/
  opC_dualC_dbaLE_dualC : ∀ x : D, opC (dualC x) ⊑ dualC x

export IsS5DBA (dualI_dbaLE_opI_dualI opC_dualC_dbaLE_dualC)

section S5Algebra

variable {D : Type*} [DoubleBooleanAlgebra D] [DoubleBooleanOperators D] [IsS5DBA D]

/-- Derived Brouwerian inequality for the interior operator in an S5 DBA:
$x \sqcap x \sqsubseteq \mathbf{I}(\mathbf{I}^d(x))$. -/
theorem inf_self_dbaLE_opI_dualI (x : D) : x ⊓ x ⊑ opI (dualI x) :=
  dbaLE_trans (inf_self_dbaLE_dualI x) (dualI_dbaLE_opI_dualI x)

/-- Derived Brouwerian inequality for the closure operator in an S5 DBA:
$\mathbf{C}(\mathbf{C}^d(x)) \sqsubseteq x \sqcup x$. -/
theorem opC_dualC_dbaLE_sup_self (x : D) : opC (dualC x) ⊑ x ⊔ x :=
  dbaLE_trans (opC_dualC_dbaLE_dualC x) (dualC_dbaLE_sup_self x)

/-- Modal collapse identity $\mathbf{I}(\mathbf{I}^d(x)) = \mathbf{I}^d(x)$ in any S5 DBA. -/
@[simp, grind =] theorem opI_dualI_eq_dualI (x : D) : opI (dualI x) = dualI x := by
  have h := (dbaLE_antisymm_iff.mp ⟨opI_dbaLE (dualI x), dualI_dbaLE_opI_dualI x⟩).1
  simpa only [opI_idem_inf, dualI_idem_inf] using h

/-- Modal collapse identity $\mathbf{C}(\mathbf{C}^d(x)) = \mathbf{C}^d(x)$ in any S5 DBA. -/
@[simp, grind =] theorem opC_dualC_eq_dualC (x : D) : opC (dualC x) = dualC x := by
  have h := (dbaLE_antisymm_iff.mp ⟨opC_dualC_dbaLE_dualC x, dbaLE_opC (dualC x)⟩).2
  simpa only [opC_idem_sup, dualC_idem_sup] using h

/-- Modal collapse identity $\mathbf{I}^d(\mathbf{I}(x)) = \mathbf{I}(x)$ in any S5 DBA. -/
@[simp, grind =] theorem dualI_opI_eq_opI (x : D) : dualI (opI x) = opI x := by
  have h := congrArg neg (opI_dualI_eq_dualI (neg x))
  rw [dualI_neg, neg_neg_eq_inf_self, opI_idem_inf] at h
  simpa only [dualI_def] using h

/-- Modal collapse identity $\mathbf{C}^d(\mathbf{C}(x)) = \mathbf{C}(x)$ in any S5 DBA. -/
@[simp, grind =] theorem dualC_opC_eq_opC (x : D) : dualC (opC x) = opC x := by
  have h := congrArg opp (opC_dualC_eq_dualC (opp x))
  rw [dualC_opp, opp_opp_eq_sup_self, opC_idem_sup] at h
  simpa only [dualC_def] using h

end S5Algebra

/-- Homomorphic images of topological DBAs under surjective operator-preserving homomorphisms are
topological DBAs. -/
theorem IsTopologicalDBA.of_surjective {D E : Type*}
    [DoubleBooleanAlgebra D] [DoubleBooleanOperators D]
    [DoubleBooleanAlgebra E] [DoubleBooleanOperators E]
    {f : DoubleBooleanOpHom D E} (hf : Function.Surjective f) [IsTopologicalDBA D] :
    IsTopologicalDBA E where
  opI_dbaLE y := by
    obtain ⟨x, rfl⟩ := hf y
    rw [← f.map_opI]
    exact f.map_dbaLE (opI_dbaLE x)
  dbaLE_opC y := by
    obtain ⟨x, rfl⟩ := hf y
    rw [← f.map_opC]
    exact f.map_dbaLE (dbaLE_opC x)
  opI_opI y := by
    obtain ⟨x, rfl⟩ := hf y
    rw [← f.map_opI, ← f.map_opI, opI_opI]
  opC_opC y := by
    obtain ⟨x, rfl⟩ := hf y
    rw [← f.map_opC, ← f.map_opC, opC_opC]

/-- Homomorphic images of S5 DBAs under surjective operator-preserving homomorphisms are
S5 DBAs. -/
theorem IsS5DBA.of_surjective {D E : Type*}
    [DoubleBooleanAlgebra D] [DoubleBooleanOperators D]
    [DoubleBooleanAlgebra E] [DoubleBooleanOperators E]
    {f : DoubleBooleanOpHom D E} (hf : Function.Surjective f) [IsS5DBA D] :
    IsS5DBA E :=
  let _ : IsTopologicalDBA E := IsTopologicalDBA.of_surjective hf
  { dualI_dbaLE_opI_dualI y := by
      obtain ⟨x, rfl⟩ := hf y
      rw [← f.map_dualI, ← f.map_opI]
      exact f.map_dbaLE (dualI_dbaLE_opI_dualI x)
    opC_dualC_dbaLE_dualC y := by
      obtain ⟨x, rfl⟩ := hf y
      rw [← f.map_dualC, ← f.map_opC]
      exact f.map_dbaLE (opC_dualC_dbaLE_dualC x) }

/-! ### 3. Kripke-context frame correspondence on `ComplexAlgebra` -/

namespace ComplexAlgebra

section Correspondence

variable {G M : Type*} {I : G → M → Prop} {R : G → G → Prop} {S : M → M → Prop}

private def ofExtent (I : G → M → Prop) (R : G → G → Prop) (S : M → M → Prop) (A : Set G) :
    ComplexAlgebra I R S :=
  ⟨⟨A, upperPolar I A, Or.inl rfl⟩⟩

private lemma ofExtent_extent (I : G → M → Prop) (R : G → G → Prop) (S : M → M → Prop)
    (A : Set G) : (ofExtent I R S A).extent = A := rfl

private def ofIntent (I : G → M → Prop) (R : G → G → Prop) (S : M → M → Prop) (B : Set M) :
    ComplexAlgebra I R S :=
  ⟨⟨lowerPolar I B, B, Or.inr rfl⟩⟩

private lemma ofIntent_intent (I : G → M → Prop) (R : G → G → Prop) (S : M → M → Prop)
    (B : Set M) : (ofIntent I R S B).intent = B := rfl

private lemma intent_subset_upperPolar (p : ComplexAlgebra I R S) :
    p.intent ⊆ upperPolar I p.extent := by
  rcases p.toSemiconcept.upperPolar_eq_or_lowerPolar_eq with h | h
  · rw [extent_def, intent_def, h]
  · rw [extent_def, intent_def, ← h]
    exact subset_upperPolar_lowerPolar I p.toSemiconcept.intent

private lemma extent_subset_lowerPolar (p : ComplexAlgebra I R S) :
    p.extent ⊆ lowerPolar I p.intent := by
  rcases p.toSemiconcept.upperPolar_eq_or_lowerPolar_eq with h | h
  · rw [extent_def, intent_def, ← h]
    exact subset_lowerPolar_upperPolar I p.toSemiconcept.extent
  · rw [extent_def, intent_def, h]

/-- Reflexivity of `R` corresponds to the interior contraction axiom
$\forall p,\, \mathbf{I}(p) \sqsubseteq p$ on `ComplexAlgebra I R S`. -/
theorem forall_opI_dbaLE_iff_refl :
    (∀ p : ComplexAlgebra I R S, opI p ⊑ p) ↔ Std.Refl R := by
  constructor
  · intro h
    refine ⟨fun g ↦ ?_⟩
    have hsub : lowerApprox R ({g}ᶜ : Set G) ⊆ ({g}ᶜ : Set G) :=
      ((dbaLE_iff _ _).mp (h (ofExtent I R S {g}ᶜ))).1
    have hnot : g ∉ lowerApprox R ({g}ᶜ : Set G) := fun hg ↦ hsub hg rfl
    simp only [mem_lowerApprox, Set.mem_compl_iff, Set.mem_singleton_iff,
      not_forall, not_not] at hnot
    rcases hnot with ⟨g₁, hgg₁, hg₁⟩
    rwa [hg₁] at hgg₁
  · intro hR p
    rw [dbaLE_iff, opI_extent, opI_intent]
    have hsub : lowerApprox R p.extent ⊆ p.extent := lowerApprox_subset R p.extent
    exact ⟨hsub, (intent_subset_upperPolar p).trans (upperPolar_anti I hsub)⟩

/-- Reflexivity of `S` corresponds to the closure extensivity axiom
$\forall p,\, p \sqsubseteq \mathbf{C}(p)$ on `ComplexAlgebra I R S`. -/
theorem forall_dbaLE_opC_iff_refl :
    (∀ p : ComplexAlgebra I R S, p ⊑ opC p) ↔ Std.Refl S := by
  constructor
  · intro h
    refine ⟨fun m ↦ ?_⟩
    have hsub : lowerApprox S ({m}ᶜ : Set M) ⊆ ({m}ᶜ : Set M) :=
      ((dbaLE_iff _ _).mp (h (ofIntent I R S {m}ᶜ))).2
    have hnot : m ∉ lowerApprox S ({m}ᶜ : Set M) := fun hm ↦ hsub hm rfl
    simp only [mem_lowerApprox, Set.mem_compl_iff, Set.mem_singleton_iff,
      not_forall, not_not] at hnot
    rcases hnot with ⟨m₁, hmm₁, hm₁⟩
    rwa [hm₁] at hmm₁
  · intro hS p
    rw [dbaLE_iff, opC_extent, opC_intent]
    have hsub : lowerApprox S p.intent ⊆ p.intent := lowerApprox_subset S p.intent
    exact ⟨(extent_subset_lowerPolar p).trans (lowerPolar_anti I hsub), hsub⟩

/-- Transitivity of `R` corresponds to the interior positive introspection axiom
$\forall p,\, \mathbf{I}(p) \sqsubseteq \mathbf{I}(\mathbf{I}(p))$ on `ComplexAlgebra I R S`. -/
theorem forall_opI_dbaLE_opI_opI_iff_trans :
    (∀ p : ComplexAlgebra I R S, opI p ⊑ opI (opI p)) ↔ IsTrans G R := by
  constructor
  · intro h
    refine ⟨fun g₁ g₂ g₃ h12 h23 ↦ ?_⟩
    have hsub : lowerApprox R (afterSet R g₁) ⊆ lowerApprox R (lowerApprox R (afterSet R g₁)) :=
      ((dbaLE_iff _ _).mp (h (ofExtent I R S (afterSet R g₁)))).1
    have hg₁ : g₁ ∈ lowerApprox R (afterSet R g₁) := fun _ hy ↦ hy
    exact hsub hg₁ g₂ h12 g₃ h23
  · intro hT p
    rw [dbaLE_iff, opI_extent, opI_intent, opI_extent, opI_extent]
    have hsub : lowerApprox R p.extent ⊆ lowerApprox R (lowerApprox R p.extent) :=
      lowerApprox_subset_lowerApprox_lowerApprox R p.extent
    exact ⟨hsub, upperPolar_anti I hsub⟩

/-- Transitivity of `S` corresponds to the closure positive introspection axiom
$\forall p,\, \mathbf{C}(\mathbf{C}(p)) \sqsubseteq \mathbf{C}(p)$ on `ComplexAlgebra I R S`. -/
theorem forall_opC_opC_dbaLE_opC_iff_trans :
    (∀ p : ComplexAlgebra I R S, opC (opC p) ⊑ opC p) ↔ IsTrans M S := by
  constructor
  · intro h
    refine ⟨fun m₁ m₂ m₃ h12 h23 ↦ ?_⟩
    have hsub : lowerApprox S (afterSet S m₁) ⊆ lowerApprox S (lowerApprox S (afterSet S m₁)) :=
      ((dbaLE_iff _ _).mp (h (ofIntent I R S (afterSet S m₁)))).2
    have hm₁ : m₁ ∈ lowerApprox S (afterSet S m₁) := fun _ hy ↦ hy
    exact hsub hm₁ m₂ h12 m₃ h23
  · intro hT p
    rw [dbaLE_iff, opC_extent, opC_intent, opC_intent, opC_intent]
    have hsub : lowerApprox S p.intent ⊆ lowerApprox S (lowerApprox S p.intent) :=
      lowerApprox_subset_lowerApprox_lowerApprox S p.intent
    exact ⟨lowerPolar_anti I hsub, hsub⟩

/-- **S4 Frame Correspondence**: `ComplexAlgebra I R S` is a topological double Boolean algebra
if and only if both `R` and `S` are reflexive and transitive. -/
theorem isTopologicalDBA_iff_refl_trans :
    IsTopologicalDBA (ComplexAlgebra I R S) ↔
      Std.Refl R ∧ Std.Refl S ∧ IsTrans G R ∧ IsTrans M S := by
  constructor
  · intro hTop
    refine ⟨forall_opI_dbaLE_iff_refl.mp hTop.opI_dbaLE,
      forall_dbaLE_opC_iff_refl.mp hTop.dbaLE_opC,
      forall_opI_dbaLE_opI_opI_iff_trans.mp fun (p : ComplexAlgebra I R S) ↦ ?_,
      forall_opC_opC_dbaLE_opC_iff_trans.mp fun (p : ComplexAlgebra I R S) ↦ ?_⟩
    · rw [hTop.opI_opI p]
      exact dbaLE_refl _
    · rw [hTop.opC_opC p]
      exact dbaLE_refl _
  · rintro ⟨hRR, hRS, hTR, hTS⟩
    exact instIsTopologicalDBA

/-- Symmetry of `R` corresponds to the interior Brouwerian axiom
$\forall p,\, p \sqcap p \sqsubseteq \mathbf{I}(\mathbf{I}^d(p))$ on `ComplexAlgebra I R S`. -/
theorem forall_inf_self_dbaLE_opI_dualI_iff_symm :
    (∀ p : ComplexAlgebra I R S, p ⊓ p ⊑ opI (dualI p)) ↔ Std.Symm R := by
  constructor
  · intro h
    refine ⟨fun x y hxy ↦ ?_⟩
    have hsub : ({x} : Set G) ⊆ lowerApprox R (upperApprox R {x}) := by
      have h1 := ((dbaLE_iff _ _).mp (h (ofExtent I R S {x}))).1
      simpa only [inf_extent, Set.inter_self, opI_extent, dualI_extent, ofExtent_extent] using h1
    rcases hsub (Set.mem_singleton x) y hxy with ⟨w, hyw, hw⟩
    rwa [Set.mem_singleton_iff.mp hw] at hyw
  · intro hS p
    rw [dbaLE_iff, inf_extent, inf_intent, Set.inter_self, opI_extent, opI_intent, dualI_extent]
    have hsub : p.extent ⊆ lowerApprox R (upperApprox R p.extent) :=
      subset_lowerApprox_upperApprox R p.extent
    exact ⟨hsub, upperPolar_anti I hsub⟩

/-- Symmetry of `S` corresponds to the closure Brouwerian axiom
$\forall p,\, \mathbf{C}(\mathbf{C}^d(p)) \sqsubseteq p \sqcup p$ on `ComplexAlgebra I R S`. -/
theorem forall_opC_dualC_dbaLE_sup_self_iff_symm :
    (∀ p : ComplexAlgebra I R S, opC (dualC p) ⊑ p ⊔ p) ↔ Std.Symm S := by
  constructor
  · intro h
    refine ⟨fun x y hxy ↦ ?_⟩
    have hsub : ({x} : Set M) ⊆ lowerApprox S (upperApprox S {x}) := by
      have h2 := ((dbaLE_iff _ _).mp (h (ofIntent I R S {x}))).2
      simpa only [sup_intent, Set.inter_self, opC_intent, dualC_intent, ofIntent_intent] using h2
    rcases hsub (Set.mem_singleton x) y hxy with ⟨w, hyw, hw⟩
    rwa [Set.mem_singleton_iff.mp hw] at hyw
  · intro hS p
    rw [dbaLE_iff, sup_extent, sup_intent, Set.inter_self, opC_extent, opC_intent, dualC_intent]
    have hsub : p.intent ⊆ lowerApprox S (upperApprox S p.intent) :=
      subset_lowerApprox_upperApprox S p.intent
    exact ⟨lowerPolar_anti I hsub, hsub⟩

/-- Euclideanity of `R` corresponds to the interior S5 axiom
$\forall p,\, \mathbf{I}^d(p) \sqsubseteq \mathbf{I}(\mathbf{I}^d(p))$ on
`ComplexAlgebra I R S`. -/
theorem forall_dualI_dbaLE_opI_dualI_iff_euclidean :
    (∀ p : ComplexAlgebra I R S, dualI p ⊑ opI (dualI p)) ↔
      ∀ x y z : G, R x y → R x z → R y z := by
  constructor
  · intro h x y z hxy hxz
    have hsub : upperApprox R ({z} : Set G) ⊆ lowerApprox R (upperApprox R {z}) := by
      have h1 := ((dbaLE_iff _ _).mp (h (ofExtent I R S {z}))).1
      simpa only [opI_extent, dualI_extent, ofExtent_extent] using h1
    have hx : x ∈ upperApprox R ({z} : Set G) := ⟨z, hxz, Set.mem_singleton z⟩
    rcases hsub hx y hxy with ⟨w, hyw, hw⟩
    rwa [Set.mem_singleton_iff.mp hw] at hyw
  · intro hEuc p
    rw [dbaLE_iff, opI_extent, opI_intent, dualI_extent, dualI_intent]
    have hsub : upperApprox R p.extent ⊆ lowerApprox R (upperApprox R p.extent) := by
      rintro x ⟨z, hxz, hz⟩ y hxy
      exact ⟨z, hEuc x y z hxy hxz, hz⟩
    exact ⟨hsub, upperPolar_anti I hsub⟩

/-- Euclideanity of `S` corresponds to the closure S5 axiom
$\forall p,\, \mathbf{C}(\mathbf{C}^d(p)) \sqsubseteq \mathbf{C}^d(p)$ on
`ComplexAlgebra I R S`. -/
theorem forall_opC_dualC_dbaLE_dualC_iff_euclidean :
    (∀ p : ComplexAlgebra I R S, opC (dualC p) ⊑ dualC p) ↔
      ∀ x y z : M, S x y → S x z → S y z := by
  constructor
  · intro h x y z hxy hxz
    have hsub : upperApprox S ({z} : Set M) ⊆ lowerApprox S (upperApprox S {z}) := by
      have h2 := ((dbaLE_iff _ _).mp (h (ofIntent I R S {z}))).2
      simpa only [opC_intent, dualC_intent, ofIntent_intent] using h2
    have hx : x ∈ upperApprox S ({z} : Set M) := ⟨z, hxz, Set.mem_singleton z⟩
    rcases hsub hx y hxy with ⟨w, hyw, hw⟩
    rwa [Set.mem_singleton_iff.mp hw] at hyw
  · intro hEuc p
    rw [dbaLE_iff, opC_extent, opC_intent, dualC_extent, dualC_intent]
    have hsub : upperApprox S p.intent ⊆ lowerApprox S (upperApprox S p.intent) := by
      rintro x ⟨z, hxz, hz⟩ y hxy
      exact ⟨z, hEuc x y z hxy hxz, hz⟩
    exact ⟨lowerPolar_anti I hsub, hsub⟩

/-- **S5 Frame Correspondence**: `ComplexAlgebra I R S` is an S5 double Boolean algebra if and
only if both `R` and `S` are equivalence relations (reflexive, symmetric, and transitive). -/
theorem isS5DBA_iff_refl_symm_trans :
    IsS5DBA (ComplexAlgebra I R S) ↔
      Std.Refl R ∧ Std.Refl S ∧ Std.Symm R ∧ Std.Symm S ∧ IsTrans G R ∧ IsTrans M S := by
  constructor
  · intro hS5
    rcases isTopologicalDBA_iff_refl_trans.mp hS5.toIsTopologicalDBA with ⟨hRR, hRS, hTR, hTS⟩
    have hER := forall_dualI_dbaLE_opI_dualI_iff_euclidean.mp hS5.dualI_dbaLE_opI_dualI
    have hES := forall_opC_dualC_dbaLE_dualC_iff_euclidean.mp hS5.opC_dualC_dbaLE_dualC
    exact ⟨hRR, hRS,
      ⟨fun x y hxy ↦ hER x y x hxy (hRR.refl x)⟩,
      ⟨fun x y hxy ↦ hES x y x hxy (hRS.refl x)⟩,
      hTR, hTS⟩
  · rintro ⟨hRR, hRS, hSR, hSS, hTR, hTS⟩
    have _ : IsTopologicalDBA (ComplexAlgebra I R S) := instIsTopologicalDBA
    exact
      { dualI_dbaLE_opI_dualI :=
          forall_dualI_dbaLE_opI_dualI_iff_euclidean.mpr
            fun x y z hxy hxz ↦ hTR.trans y x z (hSR.symm x y hxy) hxz
        opC_dualC_dbaLE_dualC :=
          forall_opC_dualC_dbaLE_dualC_iff_euclidean.mpr
            fun x y z hxy hxz ↦ hTS.trans y x z (hSS.symm x y hxy) hxz }

/-- Equivalence relations `R`, `S` yield an S5 double Boolean algebra `ComplexAlgebra I R S`. -/
instance instIsS5DBA [Std.Refl R] [Std.Refl S] [Std.Symm R] [Std.Symm S]
    [IsTrans G R] [IsTrans M S] : IsS5DBA (ComplexAlgebra I R S) :=
  isS5DBA_iff_refl_symm_trans.mpr
    ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

end Correspondence

end ComplexAlgebra

/-! ### 4. Canonical S5 Kripke-context representation -/

section CanonicalS5

variable {D : Type*} [DoubleBooleanAlgebra D] [DoubleBooleanOperators D] [IsS5DBA D]

/-- For an S5 double Boolean algebra `D`, `canonicalObjRel` is symmetric. -/
instance instSymmCanonicalObjRel : Std.Symm (canonicalObjRel (D := D)) :=
  symm_canonicalObjRel_of inf_self_dbaLE_opI_dualI

/-- For an S5 double Boolean algebra `D`, `canonicalPropRel` is symmetric. -/
instance instSymmCanonicalPropRel : Std.Symm (canonicalPropRel (D := D)) :=
  symm_canonicalPropRel_of opC_dualC_dbaLE_sup_self

/-- Elementwise symmetry of `canonicalObjRel` for an S5 DBA `D`. -/
theorem symm_canonicalObjRel :
    ∀ u u₁ : PrimaryFilter D, canonicalObjRel u u₁ → canonicalObjRel u₁ u :=
  instSymmCanonicalObjRel.symm

/-- Elementwise symmetry of `canonicalPropRel` for an S5 DBA `D`. -/
theorem symm_canonicalPropRel :
    ∀ v v₁ : PrimaryIdeal D, canonicalPropRel v v₁ → canonicalPropRel v₁ v :=
  instSymmCanonicalPropRel.symm

variable (D) in
/-- The complex algebra of the canonical Kripke context of an S5 DBA `D` is an S5 DBA. -/
theorem isS5DBA_complexAlgebra_canonical :
    IsS5DBA
      (ComplexAlgebra (standardRel (D := D)) (canonicalObjRel (D := D))
        (canonicalPropRel (D := D))) :=
  ComplexAlgebra.instIsS5DBA

variable (D) in
/-- **Canonical S5 Representation Theorem**: every pure S5 double Boolean algebra `D` admits an
injective and quasi-injective operator-preserving embedding `canonicalOpHom D` into the S5 complex
algebra of its canonical Kripke context, whose accessibility relations are equivalence
relations. -/
theorem canonical_s5_representation [IsPure D] :
    Function.Injective (canonicalOpHom D) ∧
      (canonicalOpHom D).toDoubleBooleanHom.IsQuasiInjective ∧
      Std.Refl (canonicalObjRel (D := D)) ∧
      Std.Refl (canonicalPropRel (D := D)) ∧
      Std.Symm (canonicalObjRel (D := D)) ∧
      Std.Symm (canonicalPropRel (D := D)) ∧
      IsTrans (PrimaryFilter D) (canonicalObjRel (D := D)) ∧
      IsTrans (PrimaryIdeal D) (canonicalPropRel (D := D)) ∧
      IsS5DBA
        (ComplexAlgebra (standardRel (D := D)) (canonicalObjRel (D := D))
          (canonicalPropRel (D := D))) :=
  ⟨canonicalOpHom_injective, canonicalOpHom_isQuasiInjective,
    instReflCanonicalObjRel, instReflCanonicalPropRel,
    instSymmCanonicalObjRel, instSymmCanonicalPropRel,
    instIsTransCanonicalObjRel, instIsTransCanonicalPropRel,
    isS5DBA_complexAlgebra_canonical D⟩

end CanonicalS5

/-! ### 5. Concrete finite examples and separation results -/

section Witnesses

/-- Concrete nontrivial, pure, non-Boolean ($\top \sqcap \top \ne \top$) S5 complex algebra on
`Fin 2` equipped with the universal equivalence relation, whose interior and closure operators are
both distinct from the identity. -/
theorem finTwo_s5_witness :
    let univRel : Fin 2 → Fin 2 → Prop := fun _ _ ↦ True
    let K := ComplexAlgebra finTwoRel univRel univRel
    Nontrivial K ∧
      IsPure K ∧
      IsS5DBA K ∧
      (⊤ : K) ⊓ ⊤ ≠ ⊤ ∧
      (∃ x : K, opI x ≠ x) ∧
      (∃ x : K, opC x ≠ x) := by
  intro univRel K
  have hRefl : Std.Refl univRel := ⟨fun _ ↦ trivial⟩
  have hSymm : Std.Symm univRel := ⟨fun _ _ _ ↦ trivial⟩
  have hTrans : IsTrans (Fin 2) univRel := ⟨fun _ _ _ _ _ ↦ trivial⟩
  have hS5 : IsS5DBA K :=
    ComplexAlgebra.isS5DBA_iff_refl_symm_trans.mpr ⟨hRefl, hRefl, hSymm, hSymm, hTrans, hTrans⟩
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
  let x₀ : K := ComplexAlgebra.ofSemiconcept finTwoRel univRel univRel
    (Semiconcept.ofObj finTwoRel 0)
  have hx₀ : opI x₀ ≠ x₀ := fun h ↦ by
    have he := congrArg ComplexAlgebra.extent h
    have hmem : (0 : Fin 2) ∈ (opI x₀).extent := by
      rw [he, ComplexAlgebra.extent_def, ComplexAlgebra.toSemiconcept_ofSemiconcept,
        Semiconcept.ofObj_extent]
      exact Set.mem_singleton 0
    rw [ComplexAlgebra.opI_extent, mem_lowerApprox] at hmem
    have h1 : (1 : Fin 2) ∈ x₀.extent := hmem 1 trivial
    rw [ComplexAlgebra.extent_def, ComplexAlgebra.toSemiconcept_ofSemiconcept,
      Semiconcept.ofObj_extent] at h1
    exact absurd (Set.mem_singleton_iff.mp h1) (by decide)
  let x₁ : K := ComplexAlgebra.ofSemiconcept finTwoRel univRel univRel
    (Semiconcept.ofProp finTwoRel 0)
  have hx₁ : opC x₁ ≠ x₁ := fun h ↦ by
    have hi := congrArg ComplexAlgebra.intent h
    have hmem : (0 : Fin 2) ∈ (opC x₁).intent := by
      rw [hi, ComplexAlgebra.intent_def, ComplexAlgebra.toSemiconcept_ofSemiconcept,
        Semiconcept.ofProp_intent]
      exact Set.mem_singleton 0
    rw [ComplexAlgebra.opC_intent, mem_lowerApprox] at hmem
    have h1 : (1 : Fin 2) ∈ x₁.intent := hmem 1 trivial
    rw [ComplexAlgebra.intent_def, ComplexAlgebra.toSemiconcept_ofSemiconcept,
      Semiconcept.ofProp_intent] at h1
    exact absurd (Set.mem_singleton_iff.mp h1) (by decide)
  exact ⟨⟨⟨⊤, ⊥, htop_ne_bot⟩⟩, inferInstance, hS5, htop_inf, ⟨x₀, hx₀⟩, ⟨x₁, hx₁⟩⟩

/-- `ComplexAlgebra finTwoRel finTwoLe finTwoLe` is not an S5 double Boolean algebra, showing
that `IsTopologicalDBA` does not imply `IsS5DBA`. -/
theorem not_isS5DBA_finTwo : ¬ IsS5DBA (ComplexAlgebra finTwoRel finTwoLe finTwoLe) :=
  fun hS5 ↦ not_symm_finTwoLe (ComplexAlgebra.isS5DBA_iff_refl_symm_trans.mp hS5).2.2.1

/-- Separation example showing that `IsTopologicalDBA` does not imply `IsS5DBA`: the complex
algebra `ComplexAlgebra finTwoRel finTwoLe finTwoLe` is a nontrivial, pure, non-Boolean
topological DBA that fails to be S5. -/
theorem finTwo_topological_not_s5_witness :
    let K := ComplexAlgebra finTwoRel finTwoLe finTwoLe
    Nontrivial K ∧
      IsPure K ∧
      IsTopologicalDBA K ∧
      (⊤ : K) ⊓ ⊤ ≠ ⊤ ∧
      ¬ IsS5DBA K := by
  intro K
  rcases finTwo_complexAlgebra_witness with ⟨hNontriv, hPure, hTop, hNonBool, _, _⟩
  exact ⟨hNontriv, hPure, hTop, hNonBool, not_isS5DBA_finTwo⟩

end Witnesses

end Order.DoubleBooleanAlgebra
