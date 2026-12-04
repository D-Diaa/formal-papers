module

public import PaperLib.ModelTheory.GuardedFragment.Defs

/-!
# Finite $\mathrm{LFD}$ Type Models, Tree-Like Unravelling, and Decidability

This module develops the theory of finite $\mathrm{LFD}$ types, type models (quasi-models), the
constructive tree-like path unravelling operation $R(\mathfrak{M})$ (via the Path Agreement Lemma
and Truth Lemma), and effective decidability of $\mathrm{LFD}$ satisfiability via finite type-model
pruning.

## Main declarations

- `FirstOrder.Language.LFDFormula.negNorm`, `FirstOrder.Language.LFDFormula.subformulas`,
  `FirstOrder.Language.LFDFormula.allDepAtoms`, `FirstOrder.Language.LFDFormula.closure`:
  single-negation normalization ${\sim}\varphi$, subformulas, dependence atoms $D_X y$ and their
  negations, and the finite single-negation closure $\mathrm{Cl}(\psi)$ of an $\mathrm{LFD}$
  formula $\psi$.
- `FirstOrder.Language.depClosure`, `FirstOrder.Language.IsLFDType`,
  `FirstOrder.Language.DepModel.typeOf`, `FirstOrder.Language.DepModel.isLFDType_typeOf`:
  type-level dependence closure $D_X^\Delta = \{u \in V \mid D_X u \in \Delta\}$, axiomatic
  $\mathrm{LFD}$-types $\Delta \subseteq \mathrm{Cl}(\psi)$, and semantic types
  $\mathrm{tp}_\psi(\mathbb{M}, s)$ realized at admissible assignments in a dependence model.
- `FirstOrder.Language.lfdTypeEquiv`, `FirstOrder.Language.IsLFDTypeModel`,
  `FirstOrder.Language.IsLiteralLFDTypeModel`, `FirstOrder.Language.DepModel.typeModelOf`,
  `FirstOrder.Language.DepModel.isLFDTypeModel_typeModelOf`: $X$-equivalence
  $\Delta \sim_X \Delta'$ on formulas with free variables in $X$, $\mathrm{LFD}$ type models
  $\mathfrak{M}$ satisfying existential witnessing and dependence-closed universality, and the
  canonical type model induced by any dependence model.
- `FirstOrder.Language.RawPath`, `FirstOrder.Language.UnravelPath`,
  `FirstOrder.Language.UnravelCarrier`, `FirstOrder.Language.pathAssign`,
  `FirstOrder.Language.unravelStructure`, `FirstOrder.Language.unravelDepModel`: valid type paths
  in $\mathfrak{M}$, the unravelled carrier, path assignments $s_\pi$ defined via global
  $D_\emptyset$-anchors and last-reset path prefixes, and the unravelled dependence model
  $R(\mathfrak{M})$.
- `FirstOrder.Language.unravel_path_agreement`,
  `FirstOrder.Language.unravelDepModel_realize_iff`,
  `FirstOrder.Language.IsLFDTypeModel.exists_depModel_realize`,
  `FirstOrder.Language.LFDFormula.isSatisfiable_iff_exists_isLFDTypeModel`: the Path Agreement
  Lemma, the Truth Lemma
  $R(\mathfrak{M}), s_\pi \models \varphi \iff \varphi \in \mathrm{last}(\pi)$
  for $\varphi \in \mathrm{Cl}(\psi)$, the Unravelling Theorem, and completeness of $\mathrm{LFD}$
  satisfiability with respect to finite $\mathrm{LFD}$ type models.
- `FirstOrder.Language.allLFDTypes`, `FirstOrder.Language.IsWitnessedIn`,
  `FirstOrder.Language.pruneTypes`, `FirstOrder.Language.LFDFormula.decidableIsSatisfiable`,
  `FirstOrder.Language.LFDFormula.decideSat`: the finite space $\mathcal{T}(\psi)$ of
  $\mathrm{LFD}$-types, the monotone witness-pruning operator $\Phi$, and constructive
  decidability of $\mathrm{LFD}$ satisfiability.
-/

@[expose] public section

namespace FirstOrder.Language

universe u v w z

namespace LFDFormula

variable {L : Language.{u, v}} {V : Type w} {M : Type z}

/-! ### Single-Negation Normalization and Closure (`LFDFormula.closure`, Definition 2.10) -/

/-- Single-negation normalization ${\sim}\varphi$ of an $\mathrm{LFD}$ formula: strips the outer
negation when $\varphi = \neg \chi$, and prepends $\neg$ otherwise. -/
def negNorm : LFDFormula L V → LFDFormula L V
  | .not φ => φ
  | φ => .not φ

@[simp, grind =] theorem negNorm_not (φ : LFDFormula L V) : (not φ).negNorm = φ := rfl
@[simp, grind =] theorem negNorm_top : (.top : LFDFormula L V).negNorm = .not .top := rfl
@[simp, grind =] theorem negNorm_rel {n : ℕ} (R : L.Relations n) (ts : Fin n → V) :
    (rel R ts).negNorm = .not (.rel R ts) := rfl
@[simp, grind =] theorem negNorm_dep (X : Finset V) (y : V) :
    (dep X y : LFDFormula L V).negNorm = .not (.dep X y) := rfl
@[simp, grind =] theorem negNorm_and (φ ψ : LFDFormula L V) :
    (and φ ψ).negNorm = .not (.and φ ψ) := rfl
@[simp, grind =] theorem negNorm_existsDep (X : Finset V) (φ : LFDFormula L V) :
    (existsDep X φ).negNorm = .not (.existsDep X φ) := rfl
@[simp, grind =]
theorem realize_negNorm [L.Structure M] (𝕄 : DepModel L V M) (s : V → M) (φ : LFDFormula L V) :
    φ.negNorm.Realize 𝕄 s ↔ ¬ φ.Realize 𝕄 s := by cases φ <;> simp [negNorm]
@[simp, grind =]
theorem freeVars_negNorm [DecidableEq V] (φ : LFDFormula L V) :
    φ.negNorm.freeVars = φ.freeVars := by cases φ <;> rfl
@[simp, grind =]
theorem relVocab_negNorm (φ : LFDFormula L V) : φ.negNorm.relVocab = φ.relVocab := by
  cases φ <;> rfl

section Subformulas
variable [DecidableEq (LFDFormula L V)]

/-- The finite set of syntactic subformulas of an $\mathrm{LFD}$ formula $\psi$. -/
def subformulas : LFDFormula L V → Finset (LFDFormula L V)
  | .top => {.top}
  | .rel R ts => {.rel R ts}
  | .dep X y => {.dep X y}
  | .not φ => insert (.not φ) φ.subformulas
  | .and φ ψ => insert (.and φ ψ) (φ.subformulas ∪ ψ.subformulas)
  | .existsDep X φ => insert (.existsDep X φ) φ.subformulas

@[simp, grind =] theorem subformulas_top : (.top : LFDFormula L V).subformulas = {.top} := rfl
@[simp, grind =] theorem subformulas_rel {n : ℕ} (R : L.Relations n) (ts : Fin n → V) :
    (rel R ts).subformulas = {.rel R ts} := rfl
@[simp, grind =] theorem subformulas_dep (X : Finset V) (y : V) :
    (dep X y : LFDFormula L V).subformulas = {.dep X y} := rfl
@[simp, grind =] theorem subformulas_not (φ : LFDFormula L V) :
    (not φ).subformulas = insert (.not φ) φ.subformulas := rfl
@[simp, grind =] theorem subformulas_and (φ ψ : LFDFormula L V) :
    (and φ ψ).subformulas = insert (.and φ ψ) (φ.subformulas ∪ ψ.subformulas) := rfl
@[simp, grind =] theorem subformulas_existsDep (X : Finset V) (φ : LFDFormula L V) :
    (existsDep X φ).subformulas = insert (.existsDep X φ) φ.subformulas := rfl
@[simp] theorem self_mem_subformulas (φ : LFDFormula L V) : φ ∈ φ.subformulas := by
  cases φ <;> simp [subformulas]

theorem subformulas_subset_of_mem {φ ψ : LFDFormula L V} (h : φ ∈ ψ.subformulas) :
    φ.subformulas ⊆ ψ.subformulas := by
  induction ψ with
  | top | rel _ _ | dep _ _ =>
    simp only [subformulas_top, subformulas_rel, subformulas_dep, Finset.mem_singleton] at h
    exact h ▸ Finset.Subset.rfl
  | not χ ih | existsDep _ χ ih =>
    rcases Finset.mem_insert.mp h with rfl | hmem
    · exact Finset.Subset.rfl
    · exact (ih hmem).trans (Finset.subset_insert _ _)
  | and χ₁ χ₂ ih₁ ih₂ =>
    rcases Finset.mem_insert.mp h with rfl | hmem
    · exact Finset.Subset.rfl
    · rcases Finset.mem_union.mp hmem with h₁ | h₂
      · exact (ih₁ h₁).trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))
      · exact (ih₂ h₂).trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))

theorem of_not_mem_subformulas {φ ψ : LFDFormula L V} (h : .not φ ∈ ψ.subformulas) :
    φ ∈ ψ.subformulas :=
  subformulas_subset_of_mem h (Finset.mem_insert_of_mem (self_mem_subformulas φ))

theorem and_left_mem_subformulas {φ₁ φ₂ ψ : LFDFormula L V} (h : .and φ₁ φ₂ ∈ ψ.subformulas) :
    φ₁ ∈ ψ.subformulas :=
  subformulas_subset_of_mem h
    (Finset.mem_insert_of_mem (Finset.mem_union_left _ (self_mem_subformulas φ₁)))

theorem and_right_mem_subformulas {φ₁ φ₂ ψ : LFDFormula L V} (h : .and φ₁ φ₂ ∈ ψ.subformulas) :
    φ₂ ∈ ψ.subformulas :=
  subformulas_subset_of_mem h
    (Finset.mem_insert_of_mem (Finset.mem_union_right _ (self_mem_subformulas φ₂)))

theorem existsDep_body_mem_subformulas {X : Finset V} {φ ψ : LFDFormula L V}
    (h : .existsDep X φ ∈ ψ.subformulas) : φ ∈ ψ.subformulas :=
  subformulas_subset_of_mem h (Finset.mem_insert_of_mem (self_mem_subformulas φ))

theorem relVocab_subset_of_mem_subformulas {φ ψ : LFDFormula L V} (h : φ ∈ ψ.subformulas) :
    φ.relVocab ⊆ ψ.relVocab := by
  induction ψ with
  | top | rel _ _ | dep _ _ =>
    simp only [subformulas_top, subformulas_rel, subformulas_dep, Finset.mem_singleton] at h
    exact h ▸ Set.Subset.rfl
  | not χ ih | existsDep _ χ ih =>
    rcases Finset.mem_insert.mp h with rfl | hmem
    · exact Set.Subset.rfl
    · exact ih hmem
  | and χ₁ χ₂ ih₁ ih₂ =>
    rcases Finset.mem_insert.mp h with rfl | hmem
    · exact Set.Subset.rfl
    · rcases Finset.mem_union.mp hmem with h₁ | h₂
      · exact (ih₁ h₁).trans Set.subset_union_left
      · exact (ih₂ h₂).trans Set.subset_union_right

end Subformulas

section Closure
variable [Fintype V] [DecidableEq (LFDFormula L V)]

/-- The finite set of all dependence atoms $D_X y$, their negations $\neg D_X y$, $\top$, and
$\neg \top$ over a finite variable type $V$. -/
def allDepAtoms : Finset (LFDFormula L V) :=
  insert .top (insert (.not .top)
    ((Finset.univ ×ˢ Finset.univ).biUnion fun p : Finset V × V ↦
      {.dep p.1 p.2, .not (.dep p.1 p.2)}))

@[simp] theorem top_mem_allDepAtoms : (.top : LFDFormula L V) ∈ allDepAtoms :=
  Finset.mem_insert_self _ _
@[simp] theorem not_top_mem_allDepAtoms : (.not .top : LFDFormula L V) ∈ allDepAtoms :=
  Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
@[simp] theorem dep_mem_allDepAtoms (X : Finset V) (y : V) :
    (.dep X y : LFDFormula L V) ∈ allDepAtoms := by
  refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ?_))
  exact ⟨(X, y), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, by simp⟩
@[simp] theorem not_dep_mem_allDepAtoms (X : Finset V) (y : V) :
    (.not (.dep X y) : LFDFormula L V) ∈ allDepAtoms := by
  refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ?_))
  exact ⟨(X, y), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, by simp⟩

theorem mem_allDepAtoms_iff {φ : LFDFormula L V} :
    φ ∈ (allDepAtoms : Finset (LFDFormula L V)) ↔
      φ = .top ∨ φ = .not .top ∨ ∃ (X : Finset V) (y : V), φ = .dep X y ∨ φ = .not (.dep X y) := by
  simp only [allDepAtoms, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_product,
    Finset.mem_univ, true_and, Finset.mem_singleton, Prod.exists]

/-- The single-negation closure $\mathrm{Cl}(\psi)$ of an $\mathrm{LFD}$ formula $\psi$ over a
finite variable set $V$, containing all subformulas of $\psi$, their single negations, $\top$,
$\neg \top$, and all dependence literals $D_X y$ and $\neg D_X y$. -/
def closure (ψ : LFDFormula L V) : Finset (LFDFormula L V) :=
  ψ.subformulas ∪ ψ.subformulas.image negNorm ∪ allDepAtoms

theorem closure_def (ψ : LFDFormula L V) :
    ψ.closure = ψ.subformulas ∪ ψ.subformulas.image negNorm ∪ allDepAtoms := rfl
theorem subformulas_subset_closure (ψ : LFDFormula L V) : ψ.subformulas ⊆ ψ.closure :=
  Finset.subset_union_left.trans Finset.subset_union_left
theorem allDepAtoms_subset_closure (ψ : LFDFormula L V) :
    (allDepAtoms : Finset (LFDFormula L V)) ⊆ ψ.closure := Finset.subset_union_right
@[simp] theorem self_mem_closure (ψ : LFDFormula L V) : ψ ∈ ψ.closure :=
  ψ.subformulas_subset_closure ψ.self_mem_subformulas
@[simp] theorem top_mem_closure (ψ : LFDFormula L V) : .top ∈ ψ.closure :=
  ψ.allDepAtoms_subset_closure top_mem_allDepAtoms
@[simp] theorem not_top_mem_closure (ψ : LFDFormula L V) : .not .top ∈ ψ.closure :=
  ψ.allDepAtoms_subset_closure not_top_mem_allDepAtoms
@[simp] theorem bot_mem_closure (ψ : LFDFormula L V) : bot ∈ ψ.closure := not_top_mem_closure ψ
@[simp] theorem dep_mem_closure (ψ : LFDFormula L V) (X : Finset V) (y : V) :
    .dep X y ∈ ψ.closure := ψ.allDepAtoms_subset_closure (dep_mem_allDepAtoms X y)
@[simp] theorem not_dep_mem_closure (ψ : LFDFormula L V) (X : Finset V) (y : V) :
    .not (.dep X y) ∈ ψ.closure := ψ.allDepAtoms_subset_closure (not_dep_mem_allDepAtoms X y)

/-- The closure $\mathrm{Cl}(\psi)$ is closed under single-negation normalization ${\sim}$. -/
theorem negNorm_mem_closure {ψ φ : LFDFormula L V} (h : φ ∈ ψ.closure) :
    φ.negNorm ∈ ψ.closure := by
  simp only [closure, Finset.mem_union, Finset.mem_image] at h ⊢
  rcases h with (hSub | ⟨η, hη, rfl⟩) | hDep
  · exact Or.inl (Or.inr ⟨φ, hSub, rfl⟩)
  · cases η with
    | not χ => exact Or.inl (Or.inr ⟨χ, of_not_mem_subformulas hη, rfl⟩)
    | top | rel _ _ | dep _ _ | and _ _ | existsDep _ _ => exact Or.inl (Or.inl hη)
  · rw [mem_allDepAtoms_iff] at hDep ⊢
    rcases hDep with rfl | rfl | ⟨X, y, rfl | rfl⟩
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr ⟨X, y, Or.inr rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨X, y, Or.inl rfl⟩))

/-- The closure $\mathrm{Cl}(\psi)$ is closed under taking syntactic subformulas. -/
theorem subformulas_subset_of_mem_closure {ψ φ : LFDFormula L V} (h : φ ∈ ψ.closure) :
    φ.subformulas ⊆ ψ.closure := by
  simp only [closure, Finset.mem_union, Finset.mem_image] at h
  rcases h with (hSub | ⟨η, hη, rfl⟩) | hDep
  · exact (subformulas_subset_of_mem hSub).trans ψ.subformulas_subset_closure
  · cases η with
    | not χ =>
      exact (subformulas_subset_of_mem (of_not_mem_subformulas hη)).trans
        ψ.subformulas_subset_closure
    | top | rel _ _ | dep _ _ | and _ _ | existsDep _ _ =>
      intro ξ hξ
      rcases Finset.mem_insert.mp hξ with rfl | hξ'
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem negNorm hη))
      · exact ψ.subformulas_subset_closure (subformulas_subset_of_mem hη hξ')
  · rw [mem_allDepAtoms_iff] at hDep
    rcases hDep with rfl | rfl | ⟨X, y, rfl | rfl⟩ <;> intro ξ hξ <;>
      simp only [subformulas_top, subformulas_not, subformulas_dep, Finset.mem_insert,
        Finset.mem_singleton] at hξ
    · exact hξ ▸ top_mem_closure ψ
    · exact hξ.elim (fun h ↦ h ▸ not_top_mem_closure ψ) (fun h ↦ h ▸ top_mem_closure ψ)
    · exact hξ ▸ dep_mem_closure ψ X y
    · exact hξ.elim (fun h ↦ h ▸ not_dep_mem_closure ψ X y) (fun h ↦ h ▸ dep_mem_closure ψ X y)

theorem of_not_mem_closure {ψ φ : LFDFormula L V} (h : .not φ ∈ ψ.closure) :
    φ ∈ ψ.closure :=
  subformulas_subset_of_mem_closure h (Finset.mem_insert_of_mem φ.self_mem_subformulas)

theorem and_left_mem_closure {ψ φ₁ φ₂ : LFDFormula L V} (h : .and φ₁ φ₂ ∈ ψ.closure) :
    φ₁ ∈ ψ.closure :=
  subformulas_subset_of_mem_closure h
    (Finset.mem_insert_of_mem (Finset.mem_union_left _ φ₁.self_mem_subformulas))

theorem and_right_mem_closure {ψ φ₁ φ₂ : LFDFormula L V} (h : .and φ₁ φ₂ ∈ ψ.closure) :
    φ₂ ∈ ψ.closure :=
  subformulas_subset_of_mem_closure h
    (Finset.mem_insert_of_mem (Finset.mem_union_right _ φ₂.self_mem_subformulas))

theorem existsDep_body_mem_closure {ψ : LFDFormula L V} {X : Finset V} {φ : LFDFormula L V}
    (h : .existsDep X φ ∈ ψ.closure) : φ ∈ ψ.closure :=
  subformulas_subset_of_mem_closure h (Finset.mem_insert_of_mem φ.self_mem_subformulas)

theorem relVocab_subset_of_mem_closure {ψ φ : LFDFormula L V} (h : φ ∈ ψ.closure) :
    φ.relVocab ⊆ ψ.relVocab := by
  simp only [closure, Finset.mem_union, Finset.mem_image] at h
  rcases h with (hSub | ⟨η, hη, rfl⟩) | hDep
  · exact relVocab_subset_of_mem_subformulas hSub
  · rw [relVocab_negNorm]; exact relVocab_subset_of_mem_subformulas hη
  · rw [mem_allDepAtoms_iff] at hDep
    rcases hDep with rfl | rfl | ⟨X, y, rfl | rfl⟩ <;> simp

end Closure

end LFDFormula

/-! ### Dependence Closure (`depClosure`) and $\mathrm{LFD}$-Types (`IsLFDType`, Definition 2.10) -/

section LFDType

variable {L : Language.{u, v}} {V : Type w} {M : Type z}
variable [Fintype V] [DecidableEq (LFDFormula L V)]

/-- The type-level dependence closure $D_X^\Delta = \{u \in V \mid D_X u \in \Delta\}$ of a finite
variable set $X \subseteq V$ with respect to a set of formulas $\Delta$. -/
def depClosure (Δ : Finset (LFDFormula L V)) (X : Finset V) : Finset V :=
  Finset.univ.filter (fun u ↦ LFDFormula.dep X u ∈ Δ)

theorem depClosure_def (Δ : Finset (LFDFormula L V)) (X : Finset V) :
    depClosure Δ X = Finset.univ.filter (fun u ↦ LFDFormula.dep X u ∈ Δ) := rfl
@[simp, grind =] theorem mem_depClosure {Δ : Finset (LFDFormula L V)} {X : Finset V} {u : V} :
    u ∈ depClosure Δ X ↔ LFDFormula.dep X u ∈ Δ := by simp [depClosure]

/-- An $\mathrm{LFD}$-type $\Delta \subseteq \mathrm{Cl}(\psi)$ for an $\mathrm{LFD}$ formula $\psi$
over a finite variable set $V$ (Definition 2.10). -/
structure IsLFDType (ψ : LFDFormula L V) (Δ : Finset (LFDFormula L V)) : Prop where
  /-- Every formula in the type belongs to the closure $\mathrm{Cl}(\psi)$. -/
  subset_closure : Δ ⊆ ψ.closure
  /-- The propositional constant $\top$ belongs to the type. -/
  top_mem : LFDFormula.top ∈ Δ
  /-- Negation completeness ($\neg$-consistency): for every $\neg \varphi \in \mathrm{Cl}(\psi)$,
  $\neg \varphi \in \Delta \iff \varphi \notin \Delta$. -/
  not_mem_iff : ∀ {φ : LFDFormula L V}, LFDFormula.not φ ∈ ψ.closure →
    (LFDFormula.not φ ∈ Δ ↔ φ ∉ Δ)
  /-- Conjunction compatibility ($\land$-consistency): for every
  $\varphi \land \chi \in \mathrm{Cl}(\psi)$,
  $\varphi \land \chi \in \Delta \iff (\varphi \in \Delta \land \chi \in \Delta)$. -/
  and_mem_iff : ∀ {φ χ : LFDFormula L V}, LFDFormula.and φ χ ∈ ψ.closure →
    (LFDFormula.and φ χ ∈ Δ ↔ (φ ∈ Δ ∧ χ ∈ Δ))
  /-- Existential upward propagation ($\mathbb{E}$-consistency): for every
  $\mathbb{E}_X \varphi \in \mathrm{Cl}(\psi)$,
  $\varphi \in \Delta \implies \mathbb{E}_X \varphi \in \Delta$. -/
  existsDep_mem_of_mem : ∀ {X : Finset V} {φ : LFDFormula L V},
    LFDFormula.existsDep X φ ∈ ψ.closure → φ ∈ Δ → LFDFormula.existsDep X φ ∈ Δ
  /-- Projection (reflexivity of $D^\Delta$): $D_X u \in \Delta$ for all $X \subseteq V$ and
  $u \in X$. -/
  dep_refl : ∀ (X : Finset V), ∀ u ∈ X, LFDFormula.dep X u ∈ Δ
  /-- Transitivity of $D^\Delta$: if $Y \subseteq D_X^\Delta$, then
  $D_Y^\Delta \subseteq D_X^\Delta$. -/
  dep_trans : ∀ (X Y : Finset V), Y ⊆ depClosure Δ X → depClosure Δ Y ⊆ depClosure Δ X

namespace IsLFDType

variable {ψ : LFDFormula L V} {Δ : Finset (LFDFormula L V)}

theorem bot_notMem (hΔ : IsLFDType ψ Δ) : LFDFormula.bot ∉ Δ :=
  (hΔ.not_mem_iff (LFDFormula.not_top_mem_closure ψ)).mp.mt (not_not.mpr hΔ.top_mem)

theorem negNorm_mem_iff (hΔ : IsLFDType ψ Δ) {φ : LFDFormula L V} (hφ : φ ∈ ψ.closure) :
    φ.negNorm ∈ Δ ↔ φ ∉ Δ := by
  cases φ with
  | not χ => simp only [LFDFormula.negNorm_not]; rw [hΔ.not_mem_iff hφ, not_not]
  | top | rel _ _ | dep _ _ | and _ _ | existsDep _ _ =>
    exact hΔ.not_mem_iff (LFDFormula.negNorm_mem_closure hφ)

/-- Reflexivity of dependence closure: $X \subseteq D_X^\Delta$ for any $\mathrm{LFD}$-type
$\Delta$. -/
theorem subset_depClosure (hΔ : IsLFDType ψ Δ) (X : Finset V) : X ⊆ depClosure Δ X :=
  fun u hu ↦ mem_depClosure.mpr (hΔ.dep_refl X u hu)

/-- Monotonicity of dependence closure: $X \subseteq Y \implies D_X^\Delta \subseteq D_Y^\Delta$. -/
theorem depClosure_mono (hΔ : IsLFDType ψ Δ) {X Y : Finset V} (hXY : X ⊆ Y) :
    depClosure Δ X ⊆ depClosure Δ Y :=
  hΔ.dep_trans Y X (hXY.trans (hΔ.subset_depClosure Y))

/-- Idempotence of dependence closure: $D_{D_X^\Delta}^\Delta = D_X^\Delta$ for any
$\mathrm{LFD}$-type $\Delta$. -/
theorem depClosure_idem (hΔ : IsLFDType ψ Δ) (X : Finset V) :
    depClosure Δ (depClosure Δ X) = depClosure Δ X :=
  Finset.Subset.antisymm
    (hΔ.dep_trans X (depClosure Δ X) Finset.Subset.rfl)
    (hΔ.subset_depClosure (depClosure Δ X))

theorem depClosure_empty_subset (hΔ : IsLFDType ψ Δ) (X : Finset V) :
    depClosure Δ ∅ ⊆ depClosure Δ X :=
  hΔ.depClosure_mono (Finset.empty_subset X)

end IsLFDType

/-- Helper predicate checking the closure-relative conditions of `IsLFDType` on a formula in
$\mathrm{Cl}(\psi)$. -/
def IsTypeConsistentAt (Δ : Finset (LFDFormula L V)) : LFDFormula L V → Prop
  | .not φ => (.not φ ∈ Δ ↔ φ ∉ Δ)
  | .and φ χ => (.and φ χ ∈ Δ ↔ (φ ∈ Δ ∧ χ ∈ Δ))
  | .existsDep X φ => (φ ∈ Δ → .existsDep X φ ∈ Δ)
  | _ => True

instance decidableIsTypeConsistentAt (Δ : Finset (LFDFormula L V)) (φ : LFDFormula L V) :
    Decidable (IsTypeConsistentAt Δ φ) := by
  cases φ <;> unfold IsTypeConsistentAt <;> infer_instance

theorem isLFDType_iff_decidable (ψ : LFDFormula L V) (Δ : Finset (LFDFormula L V)) :
    IsLFDType ψ Δ ↔
      Δ ⊆ ψ.closure ∧
      LFDFormula.top ∈ Δ ∧
      (∀ ξ ∈ ψ.closure, IsTypeConsistentAt Δ ξ) ∧
      (∀ X : Finset V, ∀ u ∈ X, LFDFormula.dep X u ∈ Δ) ∧
      (∀ X Y : Finset V, Y ⊆ depClosure Δ X → depClosure Δ Y ⊆ depClosure Δ X) := by
  constructor
  · intro h
    refine ⟨h.subset_closure, h.top_mem, fun ξ hξ ↦ ?_, h.dep_refl, h.dep_trans⟩
    cases ξ with
    | not φ => exact h.not_mem_iff hξ
    | and φ χ => exact h.and_mem_iff hξ
    | existsDep X φ => exact h.existsDep_mem_of_mem hξ
    | top | rel _ _ | dep _ _ => trivial
  · rintro ⟨hSub, hTop, hCons, hRefl, hTrans⟩
    refine ⟨hSub, hTop, fun {φ} hξ ↦ hCons (.not φ) hξ,
      fun {φ χ} hξ ↦ hCons (.and φ χ) hξ,
      fun {X φ} hξ ↦ hCons (.existsDep X φ) hξ, hRefl, hTrans⟩

instance decidableIsLFDType [DecidableEq V] (ψ : LFDFormula L V) (Δ : Finset (LFDFormula L V)) :
    Decidable (IsLFDType ψ Δ) :=
  decidable_of_iff' _ (isLFDType_iff_decidable ψ Δ)

namespace DepModel

variable [L.Structure M]

/-- The semantic $\mathrm{LFD}$-type $\mathrm{tp}_\psi(\mathbb{M}, s) =
\{\varphi \in \mathrm{Cl}(\psi) \mid \mathbb{M}, s \models \varphi\}$ realized by an assignment
$s : V \to M$ in a dependence model $\mathbb{M}$. -/
noncomputable def typeOf (𝕄 : DepModel L V M) (ψ : LFDFormula L V) (s : V → M) :
    Finset (LFDFormula L V) :=
  @Finset.filter _ (fun φ ↦ φ.Realize 𝕄 s) (Classical.decPred _) ψ.closure

theorem typeOf_def (𝕄 : DepModel L V M) (ψ : LFDFormula L V) (s : V → M) :
    𝕄.typeOf ψ s =
      @Finset.filter _ (fun φ ↦ φ.Realize 𝕄 s) (Classical.decPred _) ψ.closure := rfl

@[simp, grind =]
theorem mem_typeOf {𝕄 : DepModel L V M} {ψ : LFDFormula L V} {s : V → M} {φ : LFDFormula L V} :
    φ ∈ 𝕄.typeOf ψ s ↔ φ ∈ ψ.closure ∧ φ.Realize 𝕄 s := by
  classical simp [typeOf]

theorem mem_depClosure_typeOf {𝕄 : DepModel L V M} {ψ : LFDFormula L V} {s : V → M}
    {X : Finset V} {u : V} :
    u ∈ depClosure (𝕄.typeOf ψ s) X ↔ (LFDFormula.dep X u).Realize 𝕄 s := by
  simp [LFDFormula.dep_mem_closure]

/-- Every admissible assignment $s \in \mathbb{M}.\mathrm{admissible}$ in a dependence model
$\mathbb{M}$ realizes a valid $\mathrm{LFD}$-type $\mathrm{tp}_\psi(\mathbb{M}, s)$. -/
theorem isLFDType_typeOf (𝕄 : DepModel L V M) (ψ : LFDFormula L V) {s : V → M}
    (hs : s ∈ 𝕄.admissible) : IsLFDType ψ (𝕄.typeOf ψ s) where
  subset_closure _ hφ := (mem_typeOf.mp hφ).1
  top_mem := mem_typeOf.mpr ⟨LFDFormula.top_mem_closure ψ, trivial⟩
  not_mem_iff {_} hNot := by simp [hNot, LFDFormula.of_not_mem_closure hNot]
  and_mem_iff {_ _} hAnd := by
    simp [hAnd, LFDFormula.and_left_mem_closure hAnd, LFDFormula.and_right_mem_closure hAnd]
  existsDep_mem_of_mem {X _} hEx hφ := by
    rw [mem_typeOf] at hφ ⊢
    exact ⟨hEx, s, hs, agreeOn_refl X s, hφ.2⟩
  dep_refl X u hu :=
    mem_typeOf.mpr ⟨LFDFormula.dep_mem_closure ψ X u, LFDFormula.realize_dep_of_mem 𝕄 s hu⟩
  dep_trans X Y hY u hu := by
    rw [mem_depClosure_typeOf] at hu ⊢
    exact fun s' hs' hAgreeX ↦ hu s' hs' fun y hy ↦
      (mem_depClosure_typeOf.mp (hY hy)) s' hs' hAgreeX

end DepModel

end LFDType

/-! ### $X$-Equivalence (`lfdTypeEquiv`) and $\mathrm{LFD}$ Type Models (`IsLFDTypeModel`,
Definition 2.11) -/

section LFDTypeModel

variable {L : Language.{u, v}} {V : Type w} {M : Type z}

section Equiv
variable [DecidableEq V]

/-- Two formula sets $\Delta, \Delta'$ are $X$-equivalent (written $\Delta \sim_X \Delta'$) if they
contain the exact same formulas $\varphi$ with $\mathrm{FV}(\varphi) \subseteq X$. -/
def lfdTypeEquiv (X : Finset V) (Δ Δ' : Finset (LFDFormula L V)) : Prop :=
  ∀ φ : LFDFormula L V, φ.freeVars ⊆ X → (φ ∈ Δ ↔ φ ∈ Δ')

theorem lfdTypeEquiv_def (X : Finset V) (Δ Δ' : Finset (LFDFormula L V)) :
    lfdTypeEquiv X Δ Δ' ↔ ∀ φ : LFDFormula L V, φ.freeVars ⊆ X → (φ ∈ Δ ↔ φ ∈ Δ') := Iff.rfl
@[refl, simp] theorem lfdTypeEquiv_refl (X : Finset V) (Δ : Finset (LFDFormula L V)) :
    lfdTypeEquiv X Δ Δ := fun _ _ ↦ Iff.rfl
theorem lfdTypeEquiv.symm {X : Finset V} {Δ Δ' : Finset (LFDFormula L V)}
    (h : lfdTypeEquiv X Δ Δ') : lfdTypeEquiv X Δ' Δ := fun φ hφ ↦ (h φ hφ).symm
theorem lfdTypeEquiv_comm (X : Finset V) (Δ Δ' : Finset (LFDFormula L V)) :
    lfdTypeEquiv X Δ Δ' ↔ lfdTypeEquiv X Δ' Δ := ⟨lfdTypeEquiv.symm, lfdTypeEquiv.symm⟩
theorem lfdTypeEquiv.trans {X : Finset V} {Δ₁ Δ₂ Δ₃ : Finset (LFDFormula L V)}
    (h₁₂ : lfdTypeEquiv X Δ₁ Δ₂) (h₂₃ : lfdTypeEquiv X Δ₂ Δ₃) :
    lfdTypeEquiv X Δ₁ Δ₃ := fun φ hφ ↦ (h₁₂ φ hφ).trans (h₂₃ φ hφ)
theorem lfdTypeEquiv.mono {X Y : Finset V} {Δ Δ' : Finset (LFDFormula L V)}
    (hXY : X ⊆ Y) (h : lfdTypeEquiv Y Δ Δ') : lfdTypeEquiv X Δ Δ' :=
  fun φ hφ ↦ h φ (hφ.trans hXY)

theorem lfdTypeEquiv_iff_filter_eq (X : Finset V) (Δ Δ' : Finset (LFDFormula L V)) :
    lfdTypeEquiv X Δ Δ' ↔
      Δ.filter (fun φ ↦ φ.freeVars ⊆ X) = Δ'.filter (fun φ ↦ φ.freeVars ⊆ X) := by
  simp only [lfdTypeEquiv, Finset.ext_iff, Finset.mem_filter]
  exact ⟨fun h φ ↦ ⟨fun ⟨h₁, h₂⟩ ↦ ⟨(h φ h₂).mp h₁, h₂⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨(h φ h₂).mpr h₁, h₂⟩⟩,
    fun h φ hφ ↦ ⟨fun h₁ ↦ ((h φ).mp ⟨h₁, hφ⟩).1, fun h₁ ↦ ((h φ).mpr ⟨h₁, hφ⟩).1⟩⟩

variable [DecidableEq (LFDFormula L V)]

theorem lfdTypeEquiv_iff_forall_mem_union (X : Finset V) (Δ Δ' : Finset (LFDFormula L V)) :
    lfdTypeEquiv X Δ Δ' ↔
      ∀ φ ∈ Δ ∪ Δ', φ.freeVars ⊆ X → (φ ∈ Δ ↔ φ ∈ Δ') := by
  refine ⟨fun h φ _ hφ ↦ h φ hφ, fun h φ hφ ↦ ?_⟩
  by_cases hMem : φ ∈ Δ ∪ Δ'
  · exact h φ hMem hφ
  · rw [Finset.mem_union, not_or] at hMem
    exact iff_of_false hMem.1 hMem.2

instance decidableLfdTypeEquiv (X : Finset V) (Δ Δ' : Finset (LFDFormula L V)) :
    Decidable (lfdTypeEquiv X Δ Δ') :=
  decidable_of_iff' _ (lfdTypeEquiv_iff_filter_eq X Δ Δ')

end Equiv

variable [Fintype V] [DecidableEq V] [DecidableEq (LFDFormula L V)]

/-- If $\Delta \sim_{D_X^\Delta} \Delta'$ for an $\mathrm{LFD}$-type $\Delta$, then
$D_X^\Delta \subseteq D_X^{\Delta'}$. -/
theorem lfdTypeEquiv.depClosure_subset {ψ : LFDFormula L V} {Δ Δ' : Finset (LFDFormula L V)}
    (hΔ : IsLFDType ψ Δ) {X : Finset V} (hEq : lfdTypeEquiv (depClosure Δ X) Δ Δ') :
    depClosure Δ X ⊆ depClosure Δ' X := by
  intro u hu
  have hFV : (LFDFormula.dep X u : LFDFormula L V).freeVars ⊆ depClosure Δ X := by
    rw [LFDFormula.freeVars_dep]
    exact Finset.insert_subset hu (hΔ.subset_depClosure X)
  rw [mem_depClosure] at hu ⊢
  exact (hEq (LFDFormula.dep X u) hFV).mp hu

/-- If $U \subseteq X$, $D_U^\Delta \subseteq X$, $D_X^{\Delta'} = X$, and $\Delta \sim_X \Delta'$
for $\mathrm{LFD}$-types $\Delta, \Delta'$, then $D_U^\Delta = D_U^{\Delta'}$. -/
theorem depClosure_eq_of_lfdTypeEquiv_of_depClosure_eq {ψ : LFDFormula L V}
    {Δ Δ' : Finset (LFDFormula L V)} (_hΔ : IsLFDType ψ Δ) (hΔ' : IsLFDType ψ Δ')
    {X U : Finset V} (hUX : U ⊆ X) (hUΔ : depClosure Δ U ⊆ X) (hXΔ' : depClosure Δ' X = X)
    (hEq : lfdTypeEquiv X Δ Δ') : depClosure Δ U = depClosure Δ' U := by
  ext u
  constructor
  · intro hu
    have huX : u ∈ X := hUΔ hu
    have hFV : (LFDFormula.dep U u : LFDFormula L V).freeVars ⊆ X := by
      rw [LFDFormula.freeVars_dep]; exact Finset.insert_subset huX hUX
    rw [mem_depClosure] at hu ⊢
    exact (hEq (LFDFormula.dep U u) hFV).mp hu
  · intro hu
    have hSub : depClosure Δ' U ⊆ depClosure Δ' X := hΔ'.depClosure_mono hUX
    rw [hXΔ'] at hSub
    have huX : u ∈ X := hSub hu
    have hFV : (LFDFormula.dep U u : LFDFormula L V).freeVars ⊆ X := by
      rw [LFDFormula.freeVars_dep]; exact Finset.insert_subset huX hUX
    rw [mem_depClosure] at hu ⊢
    exact (hEq (LFDFormula.dep U u) hFV).mpr hu

/-- An $\mathrm{LFD}$ type model $\mathfrak{M}$ for a formula $\psi$ over a finite variable set $V$
(Definition 2.11), consisting of a nonempty set of $\mathrm{LFD}$-types for $\psi$ satisfying
existential witnessing and dependence-closed universality. -/
def IsLFDTypeModel (ψ : LFDFormula L V) (𝔐 : Set (Finset (LFDFormula L V))) : Prop :=
  𝔐.Nonempty ∧
  (∀ Δ ∈ 𝔐, IsLFDType ψ Δ) ∧
  (∀ Δ ∈ 𝔐, ∀ (X : Finset V) (φ : LFDFormula L V),
    LFDFormula.existsDep X φ ∈ Δ →
      ∃ Δ' ∈ 𝔐, φ ∈ Δ' ∧ depClosure Δ' X = depClosure Δ X ∧
        lfdTypeEquiv (depClosure Δ X) Δ Δ') ∧
  (∀ Δ ∈ 𝔐, ∀ Δ' ∈ 𝔐,
    depClosure Δ' ∅ = depClosure Δ ∅ ∧ lfdTypeEquiv (depClosure Δ ∅) Δ Δ')

theorem isLFDTypeModel_def (ψ : LFDFormula L V) (𝔐 : Set (Finset (LFDFormula L V))) :
    IsLFDTypeModel ψ 𝔐 ↔
      𝔐.Nonempty ∧
      (∀ Δ ∈ 𝔐, IsLFDType ψ Δ) ∧
      (∀ Δ ∈ 𝔐, ∀ (X : Finset V) (φ : LFDFormula L V),
        LFDFormula.existsDep X φ ∈ Δ →
          ∃ Δ' ∈ 𝔐, φ ∈ Δ' ∧ depClosure Δ' X = depClosure Δ X ∧
            lfdTypeEquiv (depClosure Δ X) Δ Δ') ∧
      (∀ Δ ∈ 𝔐, ∀ Δ' ∈ 𝔐,
        depClosure Δ' ∅ = depClosure Δ ∅ ∧ lfdTypeEquiv (depClosure Δ ∅) Δ Δ') := Iff.rfl

namespace IsLFDTypeModel

variable {ψ : LFDFormula L V} {𝔐 : Set (Finset (LFDFormula L V))}

theorem nonempty (h𝔐 : IsLFDTypeModel ψ 𝔐) : 𝔐.Nonempty := h𝔐.1
theorem is_type (h𝔐 : IsLFDTypeModel ψ 𝔐) : ∀ Δ ∈ 𝔐, IsLFDType ψ Δ := h𝔐.2.1
theorem witness (h𝔐 : IsLFDTypeModel ψ 𝔐) :
    ∀ Δ ∈ 𝔐, ∀ (X : Finset V) (φ : LFDFormula L V),
      LFDFormula.existsDep X φ ∈ Δ →
        ∃ Δ' ∈ 𝔐, φ ∈ Δ' ∧ depClosure Δ' X = depClosure Δ X ∧
          lfdTypeEquiv (depClosure Δ X) Δ Δ' := h𝔐.2.2.1
theorem universal (h𝔐 : IsLFDTypeModel ψ 𝔐) :
    ∀ Δ ∈ 𝔐, ∀ Δ' ∈ 𝔐,
      depClosure Δ' ∅ = depClosure Δ ∅ ∧ lfdTypeEquiv (depClosure Δ ∅) Δ Δ' := h𝔐.2.2.2

end IsLFDTypeModel

/-- If $\Delta \sim_{D_\emptyset^\Delta} \Delta'$ holds for all pairs
$\Delta, \Delta' \in \mathfrak{M}$, then $D_\emptyset^{\Delta'} = D_\emptyset^\Delta$ holds
automatically for all $\Delta, \Delta' \in \mathfrak{M}$. -/
theorem depClosure_empty_eq_of_forall_lfdTypeEquiv {𝔐 : Set (Finset (LFDFormula L V))}
    (hU : ∀ Δ ∈ 𝔐, ∀ Δ' ∈ 𝔐, lfdTypeEquiv (depClosure Δ ∅) Δ Δ')
    {Δ Δ' : Finset (LFDFormula L V)} (hΔ : Δ ∈ 𝔐) (hΔ' : Δ' ∈ 𝔐) :
    depClosure Δ' ∅ = depClosure Δ ∅ := by
  have sub : ∀ {A B}, A ∈ 𝔐 → B ∈ 𝔐 → depClosure A ∅ ⊆ depClosure B ∅ := by
    intro A B hA hB u hu
    have hFV : (LFDFormula.dep ∅ u : LFDFormula L V).freeVars ⊆ depClosure A ∅ := by
      rw [LFDFormula.freeVars_dep]; exact Finset.singleton_subset_iff.mpr hu
    rw [mem_depClosure] at hu ⊢
    exact (hU A hA B hB (LFDFormula.dep ∅ u) hFV).mp hu
  exact Finset.Subset.antisymm (sub hΔ' hΔ) (sub hΔ hΔ')

/-- Constructor for `IsLFDTypeModel` deriving $D_\emptyset^{\Delta'} = D_\emptyset^\Delta$
automatically from
$\forall \Delta, \Delta' \in \mathfrak{M},\ \Delta \sim_{D_\emptyset^\Delta} \Delta'$. -/
theorem IsLFDTypeModel.of_witness_universal {ψ : LFDFormula L V}
    {𝔐 : Set (Finset (LFDFormula L V))} (hNonempty : 𝔐.Nonempty)
    (hType : ∀ Δ ∈ 𝔐, IsLFDType ψ Δ)
    (hWitness : ∀ Δ ∈ 𝔐, ∀ (X : Finset V) (φ : LFDFormula L V),
      LFDFormula.existsDep X φ ∈ Δ →
        ∃ Δ' ∈ 𝔐, φ ∈ Δ' ∧ depClosure Δ' X = depClosure Δ X ∧
          lfdTypeEquiv (depClosure Δ X) Δ Δ')
    (hUniversal : ∀ Δ ∈ 𝔐, ∀ Δ' ∈ 𝔐, lfdTypeEquiv (depClosure Δ ∅) Δ Δ') :
    IsLFDTypeModel ψ 𝔐 :=
  ⟨hNonempty, hType, hWitness, fun Δ hΔ Δ' hΔ' ↦
    ⟨depClosure_empty_eq_of_forall_lfdTypeEquiv hUniversal hΔ hΔ', hUniversal Δ hΔ Δ' hΔ'⟩⟩

/-- The literal $\mathrm{LFD}$ type-model predicate from Definition 2.11 of
van Benthem--ten Cate--Koudijs (2022), requiring $\Delta \sim_{D_X^\Delta} \Delta'$ in `(witness)`
and $\Delta \sim_\emptyset \Delta'$ in `(universal)`. -/
def IsLiteralLFDTypeModel (ψ : LFDFormula L V) (𝔐 : Set (Finset (LFDFormula L V))) : Prop :=
  𝔐.Nonempty ∧
  (∀ Δ ∈ 𝔐, IsLFDType ψ Δ) ∧
  (∀ Δ ∈ 𝔐, ∀ (X : Finset V) (φ : LFDFormula L V),
    LFDFormula.existsDep X φ ∈ Δ →
      ∃ Δ' ∈ 𝔐, φ ∈ Δ' ∧ lfdTypeEquiv (depClosure Δ X) Δ Δ') ∧
  (∀ Δ ∈ 𝔐, ∀ Δ' ∈ 𝔐, lfdTypeEquiv ∅ Δ Δ')

theorem isLiteralLFDTypeModel_def (ψ : LFDFormula L V) (𝔐 : Set (Finset (LFDFormula L V))) :
    IsLiteralLFDTypeModel ψ 𝔐 ↔
      𝔐.Nonempty ∧
      (∀ Δ ∈ 𝔐, IsLFDType ψ Δ) ∧
      (∀ Δ ∈ 𝔐, ∀ (X : Finset V) (φ : LFDFormula L V),
        LFDFormula.existsDep X φ ∈ Δ →
          ∃ Δ' ∈ 𝔐, φ ∈ Δ' ∧ lfdTypeEquiv (depClosure Δ X) Δ Δ') ∧
      (∀ Δ ∈ 𝔐, ∀ Δ' ∈ 𝔐, lfdTypeEquiv ∅ Δ Δ') := Iff.rfl

/-- Every dependence-closed `IsLFDTypeModel` is also an `IsLiteralLFDTypeModel`. -/
theorem IsLFDTypeModel.toIsLiteralLFDTypeModel {ψ : LFDFormula L V}
    {𝔐 : Set (Finset (LFDFormula L V))} (h𝔐 : IsLFDTypeModel ψ 𝔐) :
    IsLiteralLFDTypeModel ψ 𝔐 :=
  ⟨h𝔐.nonempty, h𝔐.is_type,
    fun Δ hΔ X φ hEx ↦ by
      obtain ⟨Δ', hΔ', hφ, _, hEq⟩ := h𝔐.witness Δ hΔ X φ hEx
      exact ⟨Δ', hΔ', hφ, hEq⟩,
    fun Δ hΔ Δ' hΔ' ↦ (h𝔐.universal Δ hΔ Δ' hΔ').2.mono (Finset.empty_subset _)⟩

namespace DepModel

variable [L.Structure M]

/-- If two admissible assignments $s, s' \in \mathbb{M}.\mathrm{admissible}$ agree on $X$, then they
agree on $D_X^{\mathrm{tp}_\psi(\mathbb{M}, s)}$, share the same $X$-dependence closure, and have
$D_X^{\mathrm{tp}_\psi(\mathbb{M}, s)}$-equivalent types. -/
theorem depClosure_typeOf_eq_and_lfdTypeEquiv_of_agreeOn (𝕄 : DepModel L V M)
    (ψ : LFDFormula L V) {s s' : V → M} (hs : s ∈ 𝕄.admissible) (hs' : s' ∈ 𝕄.admissible)
    {X : Finset V} (hAgree : AgreeOn X s s') :
    depClosure (𝕄.typeOf ψ s') X = depClosure (𝕄.typeOf ψ s) X ∧
      lfdTypeEquiv (depClosure (𝕄.typeOf ψ s) X) (𝕄.typeOf ψ s) (𝕄.typeOf ψ s') := by
  have hAgreeDep : AgreeOn (depClosure (𝕄.typeOf ψ s) X) s s' :=
    fun u hu ↦ (mem_depClosure_typeOf.mp hu) s' hs' hAgree
  have hDepEq : depClosure (𝕄.typeOf ψ s') X = depClosure (𝕄.typeOf ψ s) X := by
    ext u
    simp only [mem_depClosure_typeOf, LFDFormula.realize_dep]
    exact ⟨fun h t ht hXt ↦ (h s hs hAgree.symm).symm.trans (h t ht (hAgree.symm.trans hXt)),
      fun h t ht hXt ↦ (h s' hs' hAgree).symm.trans (h t ht (hAgree.trans hXt))⟩
  refine ⟨hDepEq, fun φ hφ ↦ ?_⟩
  simp only [mem_typeOf, and_congr_right_iff]
  exact fun _ ↦ LFDFormula.realize_congr (hAgreeDep.mono hφ)

omit [DecidableEq V] in
/-- The canonical $\mathrm{LFD}$ type model
$\mathfrak{M}_{\mathbb{M}}^\psi = \{\mathrm{tp}_\psi(\mathbb{M}, s) \mid s \in A\}$ induced by a
dependence model $\mathbb{M} = (M, A)$. -/
noncomputable def typeModelOf (𝕄 : DepModel L V M) (ψ : LFDFormula L V) :
    Set (Finset (LFDFormula L V)) :=
  (𝕄.typeOf ψ) '' 𝕄.admissible

omit [DecidableEq V] in
theorem typeModelOf_def (𝕄 : DepModel L V M) (ψ : LFDFormula L V) :
    𝕄.typeModelOf ψ = (𝕄.typeOf ψ) '' 𝕄.admissible := rfl

omit [DecidableEq V] in
@[simp, grind =]
theorem mem_typeModelOf {𝕄 : DepModel L V M} {ψ : LFDFormula L V}
    {Δ : Finset (LFDFormula L V)} :
    Δ ∈ 𝕄.typeModelOf ψ ↔ ∃ s ∈ 𝕄.admissible, 𝕄.typeOf ψ s = Δ := Iff.rfl

/-- For every dependence model $\mathbb{M}$ and formula $\psi$, the set of semantic types
`𝕄.typeModelOf ψ` forms a valid $\mathrm{LFD}$ type model for $\psi$. -/
theorem isLFDTypeModel_typeModelOf (𝕄 : DepModel L V M) (ψ : LFDFormula L V) :
    IsLFDTypeModel ψ (𝕄.typeModelOf ψ) := by
  refine ⟨𝕄.admissible_nonempty.image (𝕄.typeOf ψ), ?_, ?_, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩; exact 𝕄.isLFDType_typeOf ψ hs
  · rintro _ ⟨s, hs, rfl⟩ X φ hEx
    rcases mem_typeOf.mp hEx with ⟨hExCl, s', hs', hAgreeX, hφReal⟩
    have hφCl : φ ∈ ψ.closure := LFDFormula.existsDep_body_mem_closure hExCl
    have hStep := 𝕄.depClosure_typeOf_eq_and_lfdTypeEquiv_of_agreeOn ψ hs hs' hAgreeX
    exact ⟨𝕄.typeOf ψ s', ⟨s', hs', rfl⟩, mem_typeOf.mpr ⟨hφCl, hφReal⟩, hStep.1, hStep.2⟩
  · rintro _ ⟨s, hs, rfl⟩ _ ⟨s', hs', rfl⟩
    exact 𝕄.depClosure_typeOf_eq_and_lfdTypeEquiv_of_agreeOn ψ hs hs' (agreeOn_empty s s')

end DepModel

end LFDTypeModel

/-! ### Constructive Unravelling of $\mathrm{LFD}$ Type Models (`\label{thm:lfd-unraveling}`,
Theorem 2.12) -/

section Unravelling

variable {L : Language.{u, v}} {V : Type w}

/-- A raw type path $\pi = (\Delta_0, [(V_1, \Delta_1), \ldots, (V_k, \Delta_k)])$ built
inductively from a root type $\Delta_0$ by step extensions $(V_i, \Delta_i)$. -/
inductive RawPath (L : Language.{u, v}) (V : Type w) : Type (max u v w)
  /-- A length-$0$ root path $(\Delta_0, [])$. -/
  | root (Δ₀ : Finset (LFDFormula L V)) : RawPath L V
  /-- A single-step extension $\pi \cdot (X, \Delta)$ of a path $\pi$. -/
  | step (π : RawPath L V) (X : Finset V) (Δ : Finset (LFDFormula L V)) : RawPath L V

namespace RawPath

/-- The terminal type $\mathrm{last}(\pi) = \Delta_k$ of a path $\pi$. -/
def last : RawPath L V → Finset (LFDFormula L V)
  | .root Δ₀ => Δ₀
  | .step _ _ Δ => Δ

@[simp, grind =] theorem last_root (Δ₀ : Finset (LFDFormula L V)) : (root Δ₀).last = Δ₀ := rfl
@[simp, grind =] theorem last_step (π : RawPath L V) (X : Finset V)
    (Δ : Finset (LFDFormula L V)) : (step π X Δ).last = Δ := rfl

/-- The initial (root) type $\Delta_0$ of a path $\pi$. -/
def first : RawPath L V → Finset (LFDFormula L V)
  | .root Δ₀ => Δ₀
  | .step π _ _ => π.first

@[simp, grind =] theorem first_root (Δ₀ : Finset (LFDFormula L V)) : (root Δ₀).first = Δ₀ := rfl
@[simp, grind =] theorem first_step (π : RawPath L V) (X : Finset V)
    (Δ : Finset (LFDFormula L V)) : (step π X Δ).first = π.first := rfl

/-- The number of steps $k$ in a path $\pi$. -/
def length : RawPath L V → ℕ
  | .root _ => 0
  | .step π _ _ => π.length + 1

@[simp, grind =] theorem length_root (Δ₀ : Finset (LFDFormula L V)) : (root Δ₀).length = 0 := rfl
@[simp, grind =] theorem length_step (π : RawPath L V) (X : Finset V)
    (Δ : Finset (LFDFormula L V)) : (step π X Δ).length = π.length + 1 := rfl

/-- Prefix relation on paths: `IsPrefix π₁ π₂` holds if $\pi_1$ is an initial prefix of $\pi_2$. -/
def IsPrefix (π₁ : RawPath L V) : RawPath L V → Prop
  | .root Δ₀ => π₁ = .root Δ₀
  | .step π X Δ => π₁ = .step π X Δ ∨ IsPrefix π₁ π

@[refl, simp] theorem isPrefix_refl (π : RawPath L V) : IsPrefix π π := by
  cases π with
  | root _ => rfl
  | step _ _ _ => exact Or.inl rfl

theorem IsPrefix.length_le {π₁ π₂ : RawPath L V} (h : IsPrefix π₁ π₂) :
    π₁.length ≤ π₂.length := by
  induction π₂ with
  | root Δ₀ => change π₁ = .root Δ₀ at h; subst h; exact le_rfl
  | step _ _ _ ih =>
    rcases h with rfl | h'
    · exact le_rfl
    · exact Nat.le_succ_of_le (ih h')

theorem IsPrefix.eq_of_length_ge {π₁ π₂ : RawPath L V} (h : IsPrefix π₁ π₂)
    (hLen : π₂.length ≤ π₁.length) : π₁ = π₂ := by
  induction π₂ with
  | root _ => exact h
  | step π _ _ _ =>
    rcases h with rfl | h'
    · rfl
    · exact False.elim (Nat.not_succ_le_self π.length (hLen.trans h'.length_le))

/-- For a variable $v \in V$ and path $\pi$, `π.lastReset v` is the prefix $\pi_{\le j(\pi, v)}$
at the last step where $v$ was not fixed ($v \notin V_j$), or the root $(\Delta_0, [])$ if $v$ was
fixed at every step. -/
def lastReset [DecidableEq V] (v : V) : RawPath L V → RawPath L V
  | .root Δ₀ => .root Δ₀
  | .step π X Δ => if v ∈ X then π.lastReset v else .step π X Δ

@[simp, grind =] theorem lastReset_root [DecidableEq V] (v : V) (Δ₀ : Finset (LFDFormula L V)) :
    (root Δ₀).lastReset v = .root Δ₀ := rfl
@[simp, grind =] theorem lastReset_step_of_mem [DecidableEq V] {v : V} {X : Finset V} (hv : v ∈ X)
    (π : RawPath L V) (Δ : Finset (LFDFormula L V)) :
    (step π X Δ).lastReset v = π.lastReset v := by simp [lastReset, hv]
@[simp, grind =] theorem lastReset_step_of_notMem [DecidableEq V] {v : V} {X : Finset V}
    (hv : v ∉ X) (π : RawPath L V) (Δ : Finset (LFDFormula L V)) :
    (step π X Δ).lastReset v = .step π X Δ := by simp [lastReset, hv]

theorem lastReset_isPrefix [DecidableEq V] (v : V) (π : RawPath L V) :
    IsPrefix (π.lastReset v) π := by
  induction π with
  | root _ => rfl
  | step π X Δ ih =>
    by_cases hv : v ∈ X
    · rw [lastReset_step_of_mem hv]; exact Or.inr ih
    · rw [lastReset_step_of_notMem hv]

theorem lastReset_length_le [DecidableEq V] (v : V) (π : RawPath L V) :
    (π.lastReset v).length ≤ π.length := (π.lastReset_isPrefix v).length_le

@[simp] theorem lastReset_first [DecidableEq V] (v : V) (π : RawPath L V) :
    (π.lastReset v).first = π.first := by
  induction π with
  | root _ => rfl
  | step π X Δ ih =>
    by_cases hv : v ∈ X
    · rw [lastReset_step_of_mem hv, ih, first_step]
    · rw [lastReset_step_of_notMem hv]

variable [Fintype V] [DecidableEq V] [DecidableEq (LFDFormula L V)]

omit [DecidableEq V] in
/-- Predicate asserting that every type occurring along a `RawPath` is a subset of
$\mathrm{Cl}(\psi)$. -/
def AllInClosure (ψ : LFDFormula L V) : RawPath L V → Prop
  | .root Δ₀ => Δ₀ ⊆ ψ.closure
  | .step π _ Δ => π.AllInClosure ψ ∧ Δ ⊆ ψ.closure

theorem AllInClosure.lastReset {ψ : LFDFormula L V} {π : RawPath L V}
    (h : π.AllInClosure ψ) (v : V) : (π.lastReset v).AllInClosure ψ := by
  induction π with
  | root _ => exact h
  | step π X Δ ih =>
    by_cases hv : v ∈ X
    · rw [lastReset_step_of_mem hv]; exact ih h.1
    · rw [lastReset_step_of_notMem hv]; exact h

/-- Encoding of a `RawPath L V` as a `List (ℕ × ℕ)` by replacing each finite variable set
$X \subseteq V$ and type $\Delta \subseteq \mathrm{Cl}(\psi)$ with their indices in
`(Finset.univ : Finset (Finset V)).toList` and `ψ.closure.powerset.toList`. -/
noncomputable def toIndexList (ψ : LFDFormula L V) : RawPath L V → List (ℕ × ℕ)
  | .root Δ₀ => [(0, ψ.closure.powerset.toList.idxOf Δ₀)]
  | .step π X Δ =>
      ((Finset.univ : Finset (Finset V)).toList.idxOf X,
        ψ.closure.powerset.toList.idxOf Δ) :: π.toIndexList ψ

/-- `toIndexList ψ` is injective on all paths whose types lie in
$\mathcal{P}(\mathrm{Cl}(\psi))$. -/
theorem toIndexList_inj {ψ : LFDFormula L V} {π₁ π₂ : RawPath L V}
    (h₁ : π₁.AllInClosure ψ) (_h₂ : π₂.AllInClosure ψ) :
    π₁.toIndexList ψ = π₂.toIndexList ψ ↔ π₁ = π₂ := by
  refine ⟨fun hEq ↦ ?_, fun hEq ↦ hEq ▸ rfl⟩
  induction π₁ generalizing π₂ with
  | root Δ₁ =>
    cases π₂ with
    | root Δ₂ =>
      simp only [toIndexList, List.cons.injEq, Prod.mk.injEq, true_and, and_true] at hEq
      have hMem₁ : Δ₁ ∈ ψ.closure.powerset.toList :=
        Finset.mem_toList.mpr (Finset.mem_powerset.mpr h₁)
      rw [(List.idxOf_inj hMem₁).mp hEq]
    | step π₂' _ _ => cases hπ₂' : π₂' <;> simp [toIndexList, hπ₂'] at hEq
  | step π₁' X₁ Δ₁ ih =>
    cases π₂ with
    | root _ => cases hπ₁' : π₁' <;> simp [toIndexList, hπ₁'] at hEq
    | step π₂' X₂ Δ₂ =>
      simp only [toIndexList, List.cons.injEq, Prod.mk.injEq] at hEq
      rcases hEq with ⟨⟨hX, hΔ⟩, hπ⟩
      have hMemX : X₁ ∈ (Finset.univ : Finset (Finset V)).toList :=
        Finset.mem_toList.mpr (Finset.mem_univ X₁)
      have hMemΔ : Δ₁ ∈ ψ.closure.powerset.toList :=
        Finset.mem_toList.mpr (Finset.mem_powerset.mpr h₁.2)
      rw [ih h₁.1 _h₂.1 hπ, (List.idxOf_inj hMemX).mp hX, (List.idxOf_inj hMemΔ).mp hΔ]

/-- A path $\pi = (\Delta_0, [(V_1, \Delta_1), \ldots, (V_k, \Delta_k)])$ is valid in a type model
$\mathfrak{M}$ if $\Delta_0, \ldots, \Delta_k \in \mathfrak{M}$ and at each step $1 \le i \le k$,
$D_{V_i}^{\Delta_{i-1}} = V_i = D_{V_i}^{\Delta_i}$ and $\Delta_{i-1} \sim_{V_i} \Delta_i$
(Theorem 2.12(1)). -/
def Valid (𝔐 : Set (Finset (LFDFormula L V))) : RawPath L V → Prop
  | .root Δ₀ => Δ₀ ∈ 𝔐
  | .step π X Δ =>
      π.Valid 𝔐 ∧ Δ ∈ 𝔐 ∧
        depClosure π.last X = X ∧ depClosure Δ X = X ∧ lfdTypeEquiv X π.last Δ

@[simp, grind =]
theorem valid_root (𝔐 : Set (Finset (LFDFormula L V))) (Δ₀ : Finset (LFDFormula L V)) :
    (root Δ₀).Valid 𝔐 ↔ Δ₀ ∈ 𝔐 := Iff.rfl
@[simp, grind =]
theorem valid_step (𝔐 : Set (Finset (LFDFormula L V))) (π : RawPath L V) (X : Finset V)
    (Δ : Finset (LFDFormula L V)) :
    (step π X Δ).Valid 𝔐 ↔
      π.Valid 𝔐 ∧ Δ ∈ 𝔐 ∧
        depClosure π.last X = X ∧ depClosure Δ X = X ∧ lfdTypeEquiv X π.last Δ := Iff.rfl

theorem Valid.last_mem {𝔐 : Set (Finset (LFDFormula L V))} {π : RawPath L V}
    (hπ : π.Valid 𝔐) : π.last ∈ 𝔐 := by
  cases π with
  | root _ => exact hπ
  | step _ _ _ => exact hπ.2.1

theorem Valid.first_mem {𝔐 : Set (Finset (LFDFormula L V))} {π : RawPath L V}
    (hπ : π.Valid 𝔐) : π.first ∈ 𝔐 := by
  induction π with
  | root _ => exact hπ
  | step _ _ _ ih => exact ih hπ.1

theorem Valid.allInClosure {ψ : LFDFormula L V} {𝔐 : Set (Finset (LFDFormula L V))}
    (h𝔐 : IsLFDTypeModel ψ 𝔐) {π : RawPath L V} (hπ : π.Valid 𝔐) :
    π.AllInClosure ψ := by
  induction π with
  | root Δ₀ => exact (h𝔐.is_type Δ₀ hπ).subset_closure
  | step _ _ Δ ih => exact ⟨ih hπ.1, (h𝔐.is_type Δ hπ.2.1).subset_closure⟩

end RawPath

variable [Fintype V] [DecidableEq V] [DecidableEq (LFDFormula L V)]

/-- The type $\Pi(\mathfrak{M})$ of valid paths in an $\mathrm{LFD}$ type model $\mathfrak{M}$. -/
def UnravelPath (𝔐 : Set (Finset (LFDFormula L V))) : Type (max u v w) :=
  {π : RawPath L V // π.Valid 𝔐}

/-- The carrier $M_{\mathfrak{M}}$ of the unravelled dependence model $R(\mathfrak{M})$, living in
universe `Type w` (the universe of $V$). Elements wrap `some (v, none)` for global
$D_\emptyset$-anchors, `some (v, some p)` for variable-tagged last-reset path prefixes, and `none`
as a default basepoint when $V$ is empty. -/
@[ext]
structure UnravelCarrier (_ψ : LFDFormula L V)
    (_𝔐 : Set (Finset (LFDFormula L V))) : Type w where
  /-- Underlying optional variable and index-encoded path prefix. -/
  val : Option (V × Option (List (ℕ × ℕ)))
  deriving DecidableEq

/-- The path assignment $s_\pi : V \to \mathrm{UnravelCarrier}\ \psi\ \mathfrak{M}$ associated to a
path $\pi$: variables in $D_\emptyset^{\mathrm{last}(\pi)}$ are mapped to the global anchor
`⟨some (v, none)⟩`, and variables outside $D_\emptyset^{\mathrm{last}(\pi)}$ are mapped to
`⟨some (v, some ((π.lastReset v).toIndexList ψ))⟩`. -/
noncomputable def pathAssign (ψ : LFDFormula L V) (𝔐 : Set (Finset (LFDFormula L V)))
    (π : RawPath L V) (v : V) : UnravelCarrier ψ 𝔐 :=
  if v ∈ depClosure π.last ∅ then ⟨some (v, none)⟩
  else ⟨some (v, some ((π.lastReset v).toIndexList ψ))⟩

theorem pathAssign_def (ψ : LFDFormula L V) (𝔐 : Set (Finset (LFDFormula L V)))
    (π : RawPath L V) (v : V) :
    pathAssign ψ 𝔐 π v =
      if v ∈ depClosure π.last ∅ then ⟨some (v, none)⟩
      else ⟨some (v, some ((π.lastReset v).toIndexList ψ))⟩ := rfl

theorem pathAssign_of_mem_depClosure_empty (ψ : LFDFormula L V)
    (𝔐 : Set (Finset (LFDFormula L V))) (π : RawPath L V) {v : V}
    (hv : v ∈ depClosure π.last ∅) : pathAssign ψ 𝔐 π v = ⟨some (v, none)⟩ := by
  simp [pathAssign, hv]

theorem pathAssign_of_notMem_depClosure_empty (ψ : LFDFormula L V)
    (𝔐 : Set (Finset (LFDFormula L V))) (π : RawPath L V) {v : V}
    (hv : v ∉ depClosure π.last ∅) :
    pathAssign ψ 𝔐 π v = ⟨some (v, some ((π.lastReset v).toIndexList ψ))⟩ := by
  simp [pathAssign, hv]

/-- Path assignments are variable-distinguished: if $s_{\pi_1}(u) = s_{\pi_2}(v)$, then $u = v$. -/
theorem pathAssign_eq_imp_var_eq {ψ : LFDFormula L V} {𝔐 : Set (Finset (LFDFormula L V))}
    {π₁ π₂ : RawPath L V} {u v : V}
    (h : pathAssign ψ 𝔐 π₁ u = pathAssign ψ 𝔐 π₂ v) : u = v := by
  have hVal := congrArg UnravelCarrier.val h
  dsimp [pathAssign] at hVal
  split_ifs at hVal <;> injection hVal with hProd <;> exact congrArg Prod.fst hProd

/-- Characterization of agreement $s_{\pi_1}(v) = s_{\pi_2}(v)$ between two valid paths in an
$\mathrm{LFD}$ type model $\mathfrak{M}$. -/
theorem pathAssign_eq_iff {ψ : LFDFormula L V} {𝔐 : Set (Finset (LFDFormula L V))}
    (h𝔐 : IsLFDTypeModel ψ 𝔐) {π₁ π₂ : RawPath L V}
    (hπ₁ : π₁.Valid 𝔐) (hπ₂ : π₂.Valid 𝔐) (v : V) :
    pathAssign ψ 𝔐 π₁ v = pathAssign ψ 𝔐 π₂ v ↔
      v ∈ depClosure π₁.last ∅ ∨ π₁.lastReset v = π₂.lastReset v := by
  have hEmptyEq : depClosure π₂.last ∅ = depClosure π₁.last ∅ :=
    (h𝔐.universal π₁.last hπ₁.last_mem π₂.last hπ₂.last_mem).1
  by_cases hv : v ∈ depClosure π₁.last ∅
  · have hv₂ : v ∈ depClosure π₂.last ∅ := hEmptyEq ▸ hv
    simp [pathAssign, hv, hv₂]
  · have hv₂ : v ∉ depClosure π₂.last ∅ := hEmptyEq ▸ hv
    simp only [pathAssign, hv, hv₂, ↓reduceIte, UnravelCarrier.mk.injEq, Option.some.injEq,
      Prod.mk.injEq, true_and, false_or]
    exact RawPath.toIndexList_inj
      ((hπ₁.allInClosure h𝔐).lastReset v) ((hπ₂.allInClosure h𝔐).lastReset v)

theorem mem_agreeSet_pathAssign_iff {ψ : LFDFormula L V} {𝔐 : Set (Finset (LFDFormula L V))}
    (h𝔐 : IsLFDTypeModel ψ 𝔐) {π₁ π₂ : RawPath L V}
    (hπ₁ : π₁.Valid 𝔐) (hπ₂ : π₂.Valid 𝔐) {v : V} :
    v ∈ agreeSet (pathAssign ψ 𝔐 π₁) (pathAssign ψ 𝔐 π₂) ↔
      v ∈ depClosure π₁.last ∅ ∨ π₁.lastReset v = π₂.lastReset v := by
  rw [mem_agreeSet, pathAssign_eq_iff h𝔐 hπ₁ hπ₂]

/-- Extending a valid path $\pi$ by a valid step $(X, \Delta)$ preserves the path assignment on
every variable $v \in X$. -/
theorem pathAssign_step_eq_of_mem {ψ : LFDFormula L V} {𝔐 : Set (Finset (LFDFormula L V))}
    (h𝔐 : IsLFDTypeModel ψ 𝔐) {π : RawPath L V} (hπ : π.Valid 𝔐)
    {X : Finset V} {Δ : Finset (LFDFormula L V)} (hΔ : Δ ∈ 𝔐) {v : V} (hv : v ∈ X) :
    pathAssign ψ 𝔐 (.step π X Δ) v = pathAssign ψ 𝔐 π v := by
  have hEmptyEq : depClosure Δ ∅ = depClosure π.last ∅ :=
    (h𝔐.universal π.last hπ.last_mem Δ hΔ).1
  simp [pathAssign, hEmptyEq, RawPath.lastReset_step_of_mem hv]

theorem agreeOn_pathAssign_step {ψ : LFDFormula L V} {𝔐 : Set (Finset (LFDFormula L V))}
    (h𝔐 : IsLFDTypeModel ψ 𝔐) {π : RawPath L V} (hπ : π.Valid 𝔐)
    {X : Finset V} {Δ : Finset (LFDFormula L V)} (hΔ : Δ ∈ 𝔐) :
    AgreeOn X (pathAssign ψ 𝔐 π) (pathAssign ψ 𝔐 (.step π X Δ)) :=
  fun _ hv ↦ (pathAssign_step_eq_of_mem h𝔐 hπ hΔ hv).symm

/-- Key reduction step for the Path Agreement Lemma: when $\pi_2 = \pi_2' \cdot (X, \Delta_2)$ is
not a prefix of $\pi_1$, the agreement set between $\pi_1$ and $\pi_2$ is the intersection of $X$
with the agreement set between $\pi_1$ and $\pi_2'$. -/
theorem agreeSet_pathAssign_step_eq_inter {ψ : LFDFormula L V}
    {𝔐 : Set (Finset (LFDFormula L V))} (h𝔐 : IsLFDTypeModel ψ 𝔐)
    {π₁ π₂' : RawPath L V} {X : Finset V} {Δ₂ : Finset (LFDFormula L V)}
    (hπ₁ : π₁.Valid 𝔐) (hπ₂ : (RawPath.step π₂' X Δ₂).Valid 𝔐)
    (hNotPref : ¬ RawPath.IsPrefix (.step π₂' X Δ₂) π₁) :
    agreeSet (pathAssign ψ 𝔐 π₁) (pathAssign ψ 𝔐 (.step π₂' X Δ₂)) =
      agreeSet (pathAssign ψ 𝔐 π₁) (pathAssign ψ 𝔐 π₂') ∩ X := by
  ext v
  simp only [Finset.mem_inter]
  have hπ₂' : π₂'.Valid 𝔐 := hπ₂.1
  have hΔ₂ : Δ₂ ∈ 𝔐 := hπ₂.2.1
  have hXΔ₂ : depClosure Δ₂ X = X := hπ₂.2.2.2.1
  have hEmptySubX : depClosure π₁.last ∅ ⊆ X := by
    have hEmptyEq : depClosure Δ₂ ∅ = depClosure π₁.last ∅ :=
      (h𝔐.universal π₁.last hπ₁.last_mem Δ₂ hΔ₂).1
    rw [← hEmptyEq, ← hXΔ₂]
    exact (h𝔐.is_type Δ₂ hΔ₂).depClosure_empty_subset X
  constructor
  · intro hv
    rw [mem_agreeSet_pathAssign_iff h𝔐 hπ₁ hπ₂] at hv
    rcases hv with hvEmpty | hReset
    · exact ⟨(mem_agreeSet_pathAssign_iff h𝔐 hπ₁ hπ₂').mpr (Or.inl hvEmpty),
        hEmptySubX hvEmpty⟩
    · have hvX : v ∈ X := by
        by_contra hvNotX
        rw [RawPath.lastReset_step_of_notMem hvNotX] at hReset
        exact hNotPref (hReset ▸ π₁.lastReset_isPrefix v)
      rw [RawPath.lastReset_step_of_mem hvX] at hReset
      exact ⟨(mem_agreeSet_pathAssign_iff h𝔐 hπ₁ hπ₂').mpr (Or.inr hReset), hvX⟩
  · rintro ⟨hvAgree, hvX⟩
    rw [mem_agreeSet] at hvAgree ⊢
    rw [pathAssign_step_eq_of_mem h𝔐 hπ₂' hΔ₂ hvX]
    exact hvAgree

/-- Generalized inductive form of the Path Agreement Lemma: for all valid paths $\pi_1, \pi_2$ in
$\mathfrak{M}$ and every subset $U \subseteq V^{s_{\pi_1}, s_{\pi_2}}$, the dependence closures
$D_U^{\mathrm{last}(\pi_1)}$ and $D_U^{\mathrm{last}(\pi_2)}$ coincide, lie inside
$V^{s_{\pi_1}, s_{\pi_2}}$, and satisfy
$\mathrm{last}(\pi_1) \sim_{D_U^{\mathrm{last}(\pi_1)}} \mathrm{last}(\pi_2)$. -/
theorem unravel_path_agreement_aux {ψ : LFDFormula L V} {𝔐 : Set (Finset (LFDFormula L V))}
    (h𝔐 : IsLFDTypeModel ψ 𝔐) :
    ∀ (n : ℕ) {π₁ π₂ : RawPath L V},
      π₁.length + π₂.length = n →
      π₁.Valid 𝔐 → π₂.Valid 𝔐 →
      ∀ {U : Finset V}, U ⊆ agreeSet (pathAssign ψ 𝔐 π₁) (pathAssign ψ 𝔐 π₂) →
        depClosure π₁.last U = depClosure π₂.last U ∧
          depClosure π₁.last U ⊆ agreeSet (pathAssign ψ 𝔐 π₁) (pathAssign ψ 𝔐 π₂) ∧
          lfdTypeEquiv (depClosure π₁.last U) π₁.last π₂.last := by
  classical
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro π₁ π₂ hLen hπ₁ hπ₂ U hU
    have step_right : ∀ {α β' : RawPath L V} {X : Finset V} {Δ₂ : Finset (LFDFormula L V)},
        α.length + (RawPath.step β' X Δ₂).length = n →
        α ≠ .step β' X Δ₂ →
        α.length ≤ (RawPath.step β' X Δ₂).length →
        α.Valid 𝔐 → (RawPath.step β' X Δ₂).Valid 𝔐 →
        ∀ {U : Finset V}, U ⊆ agreeSet (pathAssign ψ 𝔐 α) (pathAssign ψ 𝔐 (.step β' X Δ₂)) →
          depClosure α.last U = depClosure (RawPath.step β' X Δ₂).last U ∧
            depClosure α.last U ⊆ agreeSet (pathAssign ψ 𝔐 α) (pathAssign ψ 𝔐 (.step β' X Δ₂)) ∧
            lfdTypeEquiv (depClosure α.last U) α.last (RawPath.step β' X Δ₂).last := by
      intro α β' X Δ₂ hLen' hNe hLe hα hβ U' hU'
      have hNotPref : ¬ RawPath.IsPrefix (.step β' X Δ₂) α :=
        fun hPref ↦ hNe (hPref.eq_of_length_ge hLe).symm
      have hAgreeEq := agreeSet_pathAssign_step_eq_inter h𝔐 hα hβ hNotPref
      rw [hAgreeEq, Finset.subset_inter_iff] at hU'
      rcases hU' with ⟨hU'W, hU'X⟩
      have hLt : α.length + β'.length < n := by rw [← hLen', RawPath.length_step]; omega
      obtain ⟨hDepEq', hSubW', hEquiv'⟩ := ih (α.length + β'.length) hLt rfl hα hβ.1 hU'W
      have hβ'Type : IsLFDType ψ β'.last := h𝔐.is_type β'.last hβ.1.last_mem
      have hΔ₂Type : IsLFDType ψ Δ₂ := h𝔐.is_type Δ₂ hβ.2.1
      have hDepSubX : depClosure β'.last U' ⊆ X :=
        hβ.2.2.1 ▸ hβ'Type.depClosure_mono hU'X
      have hDepEqΔ₂ : depClosure β'.last U' = depClosure Δ₂ U' :=
        depClosure_eq_of_lfdTypeEquiv_of_depClosure_eq
          hβ'Type hΔ₂Type hU'X hDepSubX hβ.2.2.2.1 hβ.2.2.2.2
      have hDepαSubX : depClosure α.last U' ⊆ X := hDepEq' ▸ hDepSubX
      refine ⟨hDepEq'.trans hDepEqΔ₂, ?_, hEquiv'.trans (hβ.2.2.2.2.mono hDepαSubX)⟩
      rw [hAgreeEq, Finset.subset_inter_iff]
      exact ⟨hSubW', hDepαSubX⟩
    by_cases hEq : π₁ = π₂
    · subst hEq; simp only [agreeSet_self, Finset.subset_univ, lfdTypeEquiv_refl, and_self]
    · by_cases hLe : π₁.length ≤ π₂.length
      · cases π₂ with
        | root Δ₂ =>
          cases π₁ with
          | root Δ₁ =>
            have hΔ₁ : IsLFDType ψ Δ₁ := h𝔐.is_type Δ₁ hπ₁
            have hΔ₂ : IsLFDType ψ Δ₂ := h𝔐.is_type Δ₂ hπ₂
            have hUniv := h𝔐.universal Δ₁ hπ₁ Δ₂ hπ₂
            have hWSub : agreeSet (pathAssign ψ 𝔐 (.root Δ₁)) (pathAssign ψ 𝔐 (.root Δ₂)) ⊆
                depClosure Δ₁ ∅ := fun v hv ↦
              ((mem_agreeSet_pathAssign_iff h𝔐 hπ₁ hπ₂).mp hv).elim id fun hR ↦ False.elim (hEq hR)
            have hUSubEmpty : U ⊆ depClosure Δ₁ ∅ := hU.trans hWSub
            have hDep₁ : depClosure Δ₁ U = depClosure Δ₁ ∅ :=
              Finset.Subset.antisymm
                ((hΔ₁.depClosure_mono hUSubEmpty).trans (by simp [hΔ₁.depClosure_idem]))
                (hΔ₁.depClosure_empty_subset U)
            have hDep₂ : depClosure Δ₂ U = depClosure Δ₁ ∅ := by
              rw [← hUniv.1] at hUSubEmpty ⊢
              exact Finset.Subset.antisymm
                ((hΔ₂.depClosure_mono hUSubEmpty).trans (by simp [hΔ₂.depClosure_idem]))
                (hΔ₂.depClosure_empty_subset U)
            have hEmptySubW : depClosure Δ₁ ∅ ⊆
                agreeSet (pathAssign ψ 𝔐 (.root Δ₁)) (pathAssign ψ 𝔐 (.root Δ₂)) :=
              fun v hv ↦ (mem_agreeSet_pathAssign_iff h𝔐 hπ₁ hπ₂).mpr (Or.inl hv)
            simp only [RawPath.last_root]
            rw [hDep₁, hDep₂]
            exact ⟨rfl, hEmptySubW, hUniv.2⟩
          | step _ _ _ => simp only [RawPath.length_step, RawPath.length_root] at hLe; omega
        | step π₂' X Δ₂ => exact step_right hLen hEq hLe hπ₁ hπ₂ hU
      · have hLt : π₂.length < π₁.length := Nat.lt_of_not_ge hLe
        cases π₁ with
        | root _ => simp only [RawPath.length_root] at hLt; omega
        | step π₁' X Δ₁ =>
          have hLenSymm : π₂.length + (RawPath.step π₁' X Δ₁).length = n := by
            rw [Nat.add_comm, hLen]
          have hU_symm : U ⊆ agreeSet (pathAssign ψ 𝔐 π₂) (pathAssign ψ 𝔐 (.step π₁' X Δ₁)) := by
            rwa [agreeSet_comm]
          obtain ⟨hDepEq, hSubW, hEquiv⟩ :=
            step_right hLenSymm (Ne.symm hEq) (Nat.le_of_lt hLt) hπ₂ hπ₁ hU_symm
          rw [agreeSet_comm] at hSubW
          exact ⟨hDepEq.symm, hDepEq ▸ hSubW, (hDepEq ▸ hEquiv).symm⟩

/-- **Path Agreement Lemma for $\mathrm{LFD}$ Type Models** (Theorem 2.12(2)): for any two valid
paths $\pi_1, \pi_2 \in \Pi(\mathfrak{M})$, their agreement set
$W = V^{s_{\pi_1}, s_{\pi_2}}$ is dependence-closed in both $\mathrm{last}(\pi_1)$ and
$\mathrm{last}(\pi_2)$ and satisfies $\mathrm{last}(\pi_1) \sim_W \mathrm{last}(\pi_2)$. -/
theorem unravel_path_agreement {ψ : LFDFormula L V} {𝔐 : Set (Finset (LFDFormula L V))}
    (h𝔐 : IsLFDTypeModel ψ 𝔐) {π₁ π₂ : RawPath L V}
    (hπ₁ : π₁.Valid 𝔐) (hπ₂ : π₂.Valid 𝔐) :
    depClosure π₁.last (agreeSet (pathAssign ψ 𝔐 π₁) (pathAssign ψ 𝔐 π₂)) =
        agreeSet (pathAssign ψ 𝔐 π₁) (pathAssign ψ 𝔐 π₂) ∧
      depClosure π₂.last (agreeSet (pathAssign ψ 𝔐 π₁) (pathAssign ψ 𝔐 π₂)) =
        agreeSet (pathAssign ψ 𝔐 π₁) (pathAssign ψ 𝔐 π₂) ∧
      lfdTypeEquiv (agreeSet (pathAssign ψ 𝔐 π₁) (pathAssign ψ 𝔐 π₂)) π₁.last π₂.last := by
  let W := agreeSet (pathAssign ψ 𝔐 π₁) (pathAssign ψ 𝔐 π₂)
  obtain ⟨hEq₁₂, hSubW, hEquiv⟩ :=
    unravel_path_agreement_aux h𝔐 (π₁.length + π₂.length) rfl hπ₁ hπ₂ (Finset.Subset.rfl : W ⊆ W)
  have hW₁ : depClosure π₁.last W = W :=
    Finset.Subset.antisymm hSubW ((h𝔐.is_type π₁.last hπ₁.last_mem).subset_depClosure W)
  have hW₂ : depClosure π₂.last W = W := hEq₁₂.symm.trans hW₁
  rw [hW₁] at hEquiv
  exact ⟨hW₁, hW₂, hEquiv⟩

/-- The first-order $L$-structure $M_{\mathfrak{M}}$ on `UnravelCarrier ψ 𝔐` for the unravelled
dependence model $R(\mathfrak{M})$, where $R^{M_{\mathfrak{M}}}(s_\pi(u_1), \ldots, s_\pi(u_n))$
holds whenever $\pi \in \Pi(\mathfrak{M})$ and $R(u_1, \ldots, u_n) \in \mathrm{last}(\pi)$. -/
noncomputable instance unravelStructure (ψ : LFDFormula L V)
    (𝔐 : Set (Finset (LFDFormula L V))) : L.Structure (UnravelCarrier ψ 𝔐) where
  funMap _ _ := ⟨none⟩
  RelMap {n} R d :=
    ∃ (π : RawPath L V) (_ : π.Valid 𝔐) (ts : Fin n → V),
      d = pathAssign ψ 𝔐 π ∘ ts ∧ LFDFormula.rel R ts ∈ π.last

/-- The unravelled dependence model $R(\mathfrak{M}) = (M_{\mathfrak{M}}, A_{\mathfrak{M}})$
associated to an $\mathrm{LFD}$ type model $\mathfrak{M}$ for $\psi$ (Theorem 2.12(1)), with
admissible team $A_{\mathfrak{M}} = \{s_\pi \mid \pi \in \Pi(\mathfrak{M})\}$. -/
noncomputable def unravelDepModel {ψ : LFDFormula L V} {𝔐 : Set (Finset (LFDFormula L V))}
    (h𝔐 : IsLFDTypeModel ψ 𝔐) : DepModel L V (UnravelCarrier ψ 𝔐) where
  admissible := {s | ∃ π : RawPath L V, π.Valid 𝔐 ∧ pathAssign ψ 𝔐 π = s}
  admissible_nonempty := by
    obtain ⟨Δ₀, hΔ₀⟩ := h𝔐.nonempty
    exact ⟨pathAssign ψ 𝔐 (.root Δ₀), .root Δ₀, hΔ₀, rfl⟩

@[simp, grind =]
theorem mem_admissible_unravelDepModel {ψ : LFDFormula L V} {𝔐 : Set (Finset (LFDFormula L V))}
    (h𝔐 : IsLFDTypeModel ψ 𝔐) {s : V → UnravelCarrier ψ 𝔐} :
    s ∈ (unravelDepModel h𝔐).admissible ↔
      ∃ π : RawPath L V, π.Valid 𝔐 ∧ pathAssign ψ 𝔐 π = s := Iff.rfl

theorem pathAssign_mem_admissible_unravelDepModel {ψ : LFDFormula L V}
    {𝔐 : Set (Finset (LFDFormula L V))} (h𝔐 : IsLFDTypeModel ψ 𝔐)
    {π : RawPath L V} (hπ : π.Valid 𝔐) :
    pathAssign ψ 𝔐 π ∈ (unravelDepModel h𝔐).admissible := ⟨π, hπ, rfl⟩

/-- The unravelled dependence model $R(\mathfrak{M})$ is always a distinguished dependence model. -/
theorem isDistinguished_unravelDepModel {ψ : LFDFormula L V} {𝔐 : Set (Finset (LFDFormula L V))}
    (h𝔐 : IsLFDTypeModel ψ 𝔐) : (unravelDepModel h𝔐).IsDistinguished := by
  rintro _ ⟨π₁, _, rfl⟩ _ ⟨π₂, _, rfl⟩ u v huv
  exact pathAssign_eq_imp_var_eq huv

/-- **Truth Lemma for Unravelled $\mathrm{LFD}$ Type Models** (Theorem 2.12(3)): for every valid
path $\pi \in \Pi(\mathfrak{M})$ and every formula $\varphi \in \mathrm{Cl}(\psi)$,
$R(\mathfrak{M}), s_\pi \models \varphi \iff \varphi \in \mathrm{last}(\pi)$. -/
theorem unravelDepModel_realize_iff {ψ : LFDFormula L V} {𝔐 : Set (Finset (LFDFormula L V))}
    (h𝔐 : IsLFDTypeModel ψ 𝔐) {π : RawPath L V} (hπ : π.Valid 𝔐)
    {φ : LFDFormula L V} (hφ : φ ∈ ψ.closure) :
    φ.Realize (unravelDepModel h𝔐) (pathAssign ψ 𝔐 π) ↔ φ ∈ π.last := by
  induction φ generalizing π with
  | top => simp [(h𝔐.is_type π.last hπ.last_mem).top_mem]
  | rel R ts =>
    simp only [LFDFormula.realize_rel, Structure.RelMap]
    constructor
    · rintro ⟨π', hπ', ts', hEq, hMem'⟩
      have hts : ts = ts' := funext fun i ↦ pathAssign_eq_imp_var_eq (congrFun hEq i)
      subst hts
      have hFV : (LFDFormula.rel R ts : LFDFormula L V).freeVars ⊆
          agreeSet (pathAssign ψ 𝔐 π) (pathAssign ψ 𝔐 π') := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
        exact mem_agreeSet.mpr (congrFun hEq i)
      exact ((unravel_path_agreement h𝔐 hπ hπ').2.2 (LFDFormula.rel R ts) hFV).mpr hMem'
    · exact fun hMem ↦ ⟨π, hπ, ts, rfl, hMem⟩
  | dep X u =>
    simp only [LFDFormula.realize_dep, mem_admissible_unravelDepModel]
    constructor
    · intro hReal
      by_contra hNotMem
      have hType : IsLFDType ψ π.last := h𝔐.is_type π.last hπ.last_mem
      let V' : Finset V := depClosure π.last X
      have huNotV' : u ∉ V' := fun hu ↦ hNotMem (mem_depClosure.mp hu)
      have hV'Idem : depClosure π.last V' = V' := hType.depClosure_idem X
      let π' : RawPath L V := .step π V' π.last
      have hπ' : π'.Valid 𝔐 :=
        ⟨hπ, hπ.last_mem, hV'Idem, hV'Idem, lfdTypeEquiv_refl V' π.last⟩
      have hAgreeX : AgreeOn X (pathAssign ψ 𝔐 π) (pathAssign ψ 𝔐 π') :=
        (agreeOn_pathAssign_step h𝔐 hπ hπ.last_mem).mono (hType.subset_depClosure X)
      have hEqU : pathAssign ψ 𝔐 π u = pathAssign ψ 𝔐 π' u :=
        hReal (pathAssign ψ 𝔐 π') ⟨π', hπ', rfl⟩ hAgreeX
      have huNotEmpty : u ∉ depClosure π.last ∅ :=
        fun hu ↦ huNotV' (hType.depClosure_empty_subset X hu)
      have hResetEq : π.lastReset u = π'.lastReset u :=
        ((pathAssign_eq_iff h𝔐 hπ hπ' u).mp hEqU).elim
          (fun hEmpty ↦ False.elim (huNotEmpty hEmpty)) id
      rw [RawPath.lastReset_step_of_notMem huNotV'] at hResetEq
      have hLenLe := π.lastReset_length_le u
      rw [hResetEq, RawPath.length_step] at hLenLe
      exact Nat.not_succ_le_self π.length hLenLe
    · rintro hMem _ ⟨π', hπ', rfl⟩ hAgreeX
      have hType : IsLFDType ψ π.last := h𝔐.is_type π.last hπ.last_mem
      have huW : u ∈ depClosure π.last (agreeSet (pathAssign ψ 𝔐 π) (pathAssign ψ 𝔐 π')) :=
        hType.depClosure_mono (subset_agreeSet_iff.mpr hAgreeX) (mem_depClosure.mpr hMem)
      rw [(unravel_path_agreement h𝔐 hπ hπ').1] at huW
      exact mem_agreeSet.mp huW
  | not χ ih =>
    rw [LFDFormula.realize_not, ih hπ (LFDFormula.of_not_mem_closure hφ),
      (h𝔐.is_type π.last hπ.last_mem).not_mem_iff hφ]
  | and χ₁ χ₂ ih₁ ih₂ =>
    rw [LFDFormula.realize_and, ih₁ hπ (LFDFormula.and_left_mem_closure hφ),
      ih₂ hπ (LFDFormula.and_right_mem_closure hφ),
      (h𝔐.is_type π.last hπ.last_mem).and_mem_iff hφ]
  | existsDep X χ ih =>
    have hχ : χ ∈ ψ.closure := LFDFormula.existsDep_body_mem_closure hφ
    simp only [LFDFormula.realize_existsDep, mem_admissible_unravelDepModel]
    constructor
    · rintro ⟨_, ⟨π', hπ', rfl⟩, hAgreeX, hReal'⟩
      have hExMem' : LFDFormula.existsDep X χ ∈ π'.last :=
        (h𝔐.is_type π'.last hπ'.last_mem).existsDep_mem_of_mem hφ ((ih hπ' hχ).mp hReal')
      have hFV : (LFDFormula.existsDep X χ).freeVars ⊆
          agreeSet (pathAssign ψ 𝔐 π) (pathAssign ψ 𝔐 π') := by
        rw [LFDFormula.freeVars_existsDep, subset_agreeSet_iff]; exact hAgreeX
      exact ((unravel_path_agreement h𝔐 hπ hπ').2.2 (.existsDep X χ) hFV).mpr hExMem'
    · intro hExMem
      have hType : IsLFDType ψ π.last := h𝔐.is_type π.last hπ.last_mem
      obtain ⟨Δ', hΔ', hχMem', hDepEq, hEquiv⟩ := h𝔐.witness π.last hπ.last_mem X χ hExMem
      let V' : Finset V := depClosure π.last X
      have hV'₂ : depClosure Δ' V' = V' := by
        dsimp [V']; rw [← hDepEq, (h𝔐.is_type Δ' hΔ').depClosure_idem X]
      let π' : RawPath L V := .step π V' Δ'
      have hπ' : π'.Valid 𝔐 := ⟨hπ, hΔ', hType.depClosure_idem X, hV'₂, hEquiv⟩
      have hAgreeX : AgreeOn X (pathAssign ψ 𝔐 π) (pathAssign ψ 𝔐 π') :=
        (agreeOn_pathAssign_step h𝔐 hπ hΔ').mono (hType.subset_depClosure X)
      exact ⟨pathAssign ψ 𝔐 π', ⟨π', hπ', rfl⟩, hAgreeX, (ih hπ' hχ).mpr hχMem'⟩

/-- **The Unravelling Theorem for $\mathrm{LFD}$ Type Models** (`\label{thm:lfd-unraveling}`,
Theorem 2.12): for any $\mathrm{LFD}$ type model $\mathfrak{M}$ for $\psi$, the unravelled
dependence model $R(\mathfrak{M})$ realizes every type $\Delta \in \mathfrak{M}$. -/
theorem IsLFDTypeModel.unravelDepModel_typeOf_root {ψ : LFDFormula L V}
    {𝔐 : Set (Finset (LFDFormula L V))} (h𝔐 : IsLFDTypeModel ψ 𝔐)
    {Δ : Finset (LFDFormula L V)} (hΔ : Δ ∈ 𝔐) :
    (unravelDepModel h𝔐).typeOf ψ (pathAssign ψ 𝔐 (.root Δ)) = Δ := by
  ext φ
  rw [DepModel.mem_typeOf]
  have hValid : (RawPath.root Δ).Valid 𝔐 := hΔ
  exact ⟨fun ⟨hφCl, hReal⟩ ↦ (unravelDepModel_realize_iff h𝔐 hValid hφCl).mp hReal,
    fun hφΔ ↦ ⟨(h𝔐.is_type Δ hΔ).subset_closure hφΔ,
      (unravelDepModel_realize_iff h𝔐 hValid ((h𝔐.is_type Δ hΔ).subset_closure hφΔ)).mpr hφΔ⟩⟩

/-- Every $\mathrm{LFD}$ type model $\mathfrak{M}$ for $\psi$ containing a type $\Delta \ni \psi$
yields a distinguished dependence model satisfying $\psi$. -/
theorem IsLFDTypeModel.exists_depModel_realize {ψ : LFDFormula L V}
    {𝔐 : Set (Finset (LFDFormula L V))} (h𝔐 : IsLFDTypeModel ψ 𝔐)
    {Δ : Finset (LFDFormula L V)} (hΔ : Δ ∈ 𝔐) (hψ : ψ ∈ Δ) :
    ∃ (M : Type w) (_ : L.Structure M) (𝕄 : DepModel L V M),
      𝕄.IsDistinguished ∧ ∃ s ∈ 𝕄.admissible, ψ.Realize 𝕄 s := by
  have hValid : (RawPath.root Δ).Valid 𝔐 := hΔ
  exact ⟨UnravelCarrier ψ 𝔐, inferInstance, unravelDepModel h𝔐,
    isDistinguished_unravelDepModel h𝔐, pathAssign ψ 𝔐 (.root Δ),
    pathAssign_mem_admissible_unravelDepModel h𝔐 hValid,
    (unravelDepModel_realize_iff h𝔐 hValid ψ.self_mem_closure).mpr hψ⟩

/-- **Completeness of $\mathrm{LFD}$ Satisfiability with Respect to Type Models**: an
$\mathrm{LFD}$ formula $\psi$ over a finite variable set $V$ is satisfiable in a dependence model
if and only if there exists an $\mathrm{LFD}$ type model $\mathfrak{M}$ for $\psi$ containing a
type $\Delta \in \mathfrak{M}$ with $\psi \in \Delta$. -/
theorem LFDFormula.isSatisfiable_iff_exists_isLFDTypeModel (ψ : LFDFormula L V) :
    ψ.IsSatisfiable ↔
      ∃ 𝔐 : Set (Finset (LFDFormula L V)),
        IsLFDTypeModel ψ 𝔐 ∧ ∃ Δ ∈ 𝔐, ψ ∈ Δ := by
  constructor
  · rintro ⟨M, _, 𝕄, s, hs, hψ⟩
    exact ⟨𝕄.typeModelOf ψ, 𝕄.isLFDTypeModel_typeModelOf ψ, 𝕄.typeOf ψ s, ⟨s, hs, rfl⟩,
      DepModel.mem_typeOf.mpr ⟨ψ.self_mem_closure, hψ⟩⟩
  · rintro ⟨𝔐, h𝔐, Δ, hΔ, hψ⟩
    obtain ⟨M, _, 𝕄, _, s, hs, hReal⟩ := h𝔐.exists_depModel_realize hΔ hψ
    exact ⟨M, inferInstance, 𝕄, s, hs, hReal⟩

end Unravelling

/-! ### Effective Decidability of $\mathrm{LFD}$ Satisfiability via Greatest-Type-Model Pruning
(`\label{thm:lfd-decidability}`, Theorem 5.2) -/

section Decidability

variable {L : Language.{u, v}} {V : Type w}
variable [Fintype V] [DecidableEq V] [DecidableEq (LFDFormula L V)]

/-- The finite set $\mathcal{T}(\psi) \subseteq \mathcal{P}(\mathrm{Cl}(\psi))$ of all valid
$\mathrm{LFD}$-types for $\psi$. -/
def allLFDTypes (ψ : LFDFormula L V) : Finset (Finset (LFDFormula L V)) :=
  ψ.closure.powerset.filter (IsLFDType ψ)

theorem allLFDTypes_def (ψ : LFDFormula L V) :
    allLFDTypes ψ = ψ.closure.powerset.filter (IsLFDType ψ) := rfl

@[simp, grind =]
theorem mem_allLFDTypes {ψ : LFDFormula L V} {Δ : Finset (LFDFormula L V)} :
    Δ ∈ allLFDTypes ψ ↔ IsLFDType ψ Δ := by
  simp only [allLFDTypes, Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
  exact IsLFDType.subset_closure

/-- Bounded witness check for a single formula $\varphi \in \Delta$ inside a candidate finite type
set $\mathfrak{N}$. -/
def IsWitnessedIn (𝔑 : Finset (Finset (LFDFormula L V))) (Δ : Finset (LFDFormula L V)) :
    LFDFormula L V → Prop
  | .existsDep X χ =>
      ∃ Δ' ∈ 𝔑, χ ∈ Δ' ∧ depClosure Δ' X = depClosure Δ X ∧
        lfdTypeEquiv (depClosure Δ X) Δ Δ'
  | _ => True

instance decidableIsWitnessedIn (𝔑 : Finset (Finset (LFDFormula L V)))
    (Δ : Finset (LFDFormula L V)) (φ : LFDFormula L V) :
    Decidable (IsWitnessedIn 𝔑 Δ φ) := by
  cases φ <;> unfold IsWitnessedIn <;> infer_instance

/-- The monotone witness-pruning operator $\Phi : \mathcal{P}(\mathcal{T}(\psi)) \to
\mathcal{P}(\mathcal{T}(\psi))$ of Theorem 5.2 (`\label{thm:lfd-decidability}`), retaining those
types $\Delta \in \mathfrak{N}$ whose existential formulas $\mathbb{E}_X \chi \in \Delta$ are all
witnessed inside $\mathfrak{N}$. -/
def pruneTypes (𝔑 : Finset (Finset (LFDFormula L V))) :
    Finset (Finset (LFDFormula L V)) :=
  𝔑.filter (fun Δ ↦ ∀ φ ∈ Δ, IsWitnessedIn 𝔑 Δ φ)

theorem pruneTypes_def (𝔑 : Finset (Finset (LFDFormula L V))) :
    pruneTypes 𝔑 = 𝔑.filter (fun Δ ↦ ∀ φ ∈ Δ, IsWitnessedIn 𝔑 Δ φ) := rfl
@[simp, grind =]
theorem mem_pruneTypes {𝔑 : Finset (Finset (LFDFormula L V))} {Δ : Finset (LFDFormula L V)} :
    Δ ∈ pruneTypes 𝔑 ↔ Δ ∈ 𝔑 ∧ ∀ φ ∈ Δ, IsWitnessedIn 𝔑 Δ φ := by simp [pruneTypes]
theorem pruneTypes_subset (𝔑 : Finset (Finset (LFDFormula L V))) :
    pruneTypes 𝔑 ⊆ 𝔑 := Finset.filter_subset _ _

theorem IsWitnessedIn.mono {𝔑₁ 𝔑₂ : Finset (Finset (LFDFormula L V))}
    (hSub : 𝔑₁ ⊆ 𝔑₂) {Δ : Finset (LFDFormula L V)} {φ : LFDFormula L V}
    (h : IsWitnessedIn 𝔑₁ Δ φ) : IsWitnessedIn 𝔑₂ Δ φ := by
  cases φ with
  | existsDep X χ =>
    rcases h with ⟨Δ', hΔ', hχ, hDep, hEq⟩
    exact ⟨Δ', hSub hΔ', hχ, hDep, hEq⟩
  | top | rel _ _ | dep _ _ | not _ | and _ _ => trivial

/-- Monotonicity of the type-pruning operator $\Phi$: if $\mathfrak{N}_1 \subseteq \mathfrak{N}_2$,
then $\Phi(\mathfrak{N}_1) \subseteq \Phi(\mathfrak{N}_2)$. -/
theorem pruneTypes_mono {𝔑₁ 𝔑₂ : Finset (Finset (LFDFormula L V))}
    (hSub : 𝔑₁ ⊆ 𝔑₂) : pruneTypes 𝔑₁ ⊆ pruneTypes 𝔑₂ := by
  intro Δ hΔ
  rw [mem_pruneTypes] at hΔ ⊢
  exact ⟨hSub hΔ.1, fun φ hφ ↦ (hΔ.2 φ hφ).mono hSub⟩

/-- For a finite family $\mathfrak{N}$ of types, `(↑𝔑 : Set (Finset (LFDFormula L V)))` is an
$\mathrm{LFD}$ type model for $\psi$ if and only if $\mathfrak{N}$ is nonempty, contained in
`allLFDTypes ψ`, fixed by `pruneTypes` ($\Phi(\mathfrak{N}) = \mathfrak{N}$), and satisfies
dependence-closed universality. -/
theorem isLFDTypeModel_coe_iff (ψ : LFDFormula L V)
    (𝔑 : Finset (Finset (LFDFormula L V))) :
    IsLFDTypeModel ψ (↑𝔑 : Set (Finset (LFDFormula L V))) ↔
      𝔑.Nonempty ∧
      (∀ Δ ∈ 𝔑, IsLFDType ψ Δ) ∧
      (∀ Δ ∈ 𝔑, ∀ φ ∈ Δ, IsWitnessedIn 𝔑 Δ φ) ∧
      (∀ Δ ∈ 𝔑, ∀ Δ' ∈ 𝔑,
        depClosure Δ' ∅ = depClosure Δ ∅ ∧ lfdTypeEquiv (depClosure Δ ∅) Δ Δ') := by
  constructor
  · intro h
    refine ⟨Finset.nonempty_coe_sort.mp h.nonempty.to_subtype, h.is_type, fun Δ hΔ φ hφ ↦ ?_,
      h.universal⟩
    cases φ with
    | existsDep X χ => exact h.witness Δ hΔ X χ hφ
    | top | rel _ _ | dep _ _ | not _ | and _ _ => trivial
  · rintro ⟨hNe, hType, hWit, hUniv⟩
    exact ⟨Finset.coe_nonempty.mpr hNe, hType,
      fun Δ hΔ X χ hEx ↦ hWit Δ hΔ (.existsDep X χ) hEx, hUniv⟩

instance decidableIsLFDTypeModelCoe (ψ : LFDFormula L V)
    (𝔑 : Finset (Finset (LFDFormula L V))) :
    Decidable (IsLFDTypeModel ψ (↑𝔑 : Set (Finset (LFDFormula L V)))) :=
  decidable_of_iff' _ (isLFDTypeModel_coe_iff ψ 𝔑)

theorem pruneTypes_eq_self_of_isLFDTypeModel {ψ : LFDFormula L V}
    {𝔑 : Finset (Finset (LFDFormula L V))}
    (h𝔑 : IsLFDTypeModel ψ (↑𝔑 : Set (Finset (LFDFormula L V)))) :
    pruneTypes 𝔑 = 𝔑 := by
  ext Δ
  rw [mem_pruneTypes, and_iff_left_iff_imp]
  exact ((isLFDTypeModel_coe_iff ψ 𝔑).mp h𝔑).2.2.1 Δ

/-- Finite powerset characterization of $\mathrm{LFD}$ satisfiability: $\psi$ is satisfiable if and
only if there exists a finite subset $\mathfrak{N} \subseteq \mathcal{T}(\psi)$ forming an
$\mathrm{LFD}$ type model for $\psi$ and containing a type $\Delta \ni \psi$. -/
theorem LFDFormula.isSatisfiable_iff_exists_finset_isLFDTypeModel (ψ : LFDFormula L V) :
    ψ.IsSatisfiable ↔
      ∃ 𝔑 ∈ (allLFDTypes ψ).powerset,
        IsLFDTypeModel ψ (↑𝔑 : Set (Finset (LFDFormula L V))) ∧ ∃ Δ ∈ 𝔑, ψ ∈ Δ := by
  rw [ψ.isSatisfiable_iff_exists_isLFDTypeModel]
  constructor
  · rintro ⟨𝔐, h𝔐, Δ, hΔ, hψ⟩
    classical
    let 𝔑 : Finset (Finset (LFDFormula L V)) := (allLFDTypes ψ).filter (fun Θ ↦ Θ ∈ 𝔐)
    have hMem𝔑 : ∀ {Θ}, Θ ∈ 𝔑 ↔ Θ ∈ 𝔐 := by
      intro Θ
      simp only [𝔑, Finset.mem_filter, mem_allLFDTypes, and_iff_right_iff_imp]
      exact fun hΘ ↦ h𝔐.is_type Θ hΘ
    have hCoe : (↑𝔑 : Set (Finset (LFDFormula L V))) = 𝔐 := by ext Θ; exact hMem𝔑
    refine ⟨𝔑, Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_, Δ, hMem𝔑.mpr hΔ, hψ⟩
    rwa [hCoe]
  · rintro ⟨𝔑, _, h𝔑, Δ, hΔ, hψ⟩
    exact ⟨↑𝔑, h𝔑, Δ, hΔ, hψ⟩

/-- **Effective Decidability of $\mathrm{LFD}$ Satisfiability** (`\label{thm:lfd-decidability}`,
Theorem 5.2): satisfiability of any $\mathrm{LFD}$ formula $\psi$ over a finite variable set $V$
is constructively decidable. -/
instance LFDFormula.decidableIsSatisfiable (ψ : LFDFormula L V) :
    Decidable ψ.IsSatisfiable :=
  decidable_of_iff' _ ψ.isSatisfiable_iff_exists_finset_isLFDTypeModel

/-- Constructive Boolean decision procedure for $\mathrm{LFD}$ satisfiability over a finite
variable set $V$. -/
def LFDFormula.decideSat (ψ : LFDFormula L V) : Bool :=
  decide ψ.IsSatisfiable

@[simp, grind =]
theorem LFDFormula.decideSat_eq_true_iff (ψ : LFDFormula L V) :
    ψ.decideSat = true ↔ ψ.IsSatisfiable :=
  decide_eq_true_iff

end Decidability

end FirstOrder.Language
