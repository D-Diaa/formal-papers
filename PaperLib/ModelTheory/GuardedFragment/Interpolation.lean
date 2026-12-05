module

public import PaperLib.ModelTheory.GuardedFragment.Defs

/-!
# Weak Guarded Interpolation, Craig Interpolation for $\mathrm{LFD}$, and Vocabulary Sharpness

This module develops interpolation theory for the equality-free Guarded Fragment ($\mathrm{GF}$) and
the Logic of Functional Dependence ($\mathrm{LFD}$) over a first-order language $L$.

## Main declarations

- `FirstOrder.Language.GFFormula.guardVocab`,
  `FirstOrder.Language.GFFormula.guardVocab_subset_relVocab`: the set of relation symbols occurring
  in atomic guard positions inside a $\mathrm{GF}$ formula and its inclusion in the full relational
  vocabulary `GFFormula.relVocab`.
- `FirstOrder.Language.GFFormula.IsWeakCraigInterpolant`,
  `FirstOrder.Language.GFFormula.IsCraigInterpolant`,
  `FirstOrder.Language.LFDFormula.IsRelCraigInterpolant`,
  `FirstOrder.Language.LFDFormula.IsCraigInterpolant`: weak and full Craig interpolant predicates
  for $\mathrm{GF}$ and $\mathrm{LFD}$.
- `FirstOrder.Language.GFFormula.HasWeakCraigInterpolation`,
  `GFFormula.HasWeakCraigInterpolation.exists_universal_guard_interpolant`,
  `GFFormula.HasWeakCraigInterpolation.exists_craig_interpolant_of_guardVocab_subset`:
  the weak Craig interpolation property for the Guarded Fragment and its corollaries for universal
  guard vocabularies and shared guard vocabularies.
- `FirstOrder.Language.GFGuard.toLFDWith`, `FirstOrder.Language.GFFormula.toLFDWith`,
  `FirstOrder.Language.GFFormula.realize_toLFDWith_iff`,
  `FirstOrder.Language.LFDFormula.exists_craig_interpolant_of_guarded_encoding`: the
  expanded-signature compositional translation $\widehat{\tau}_\rho$, its semantic equivalence on
  canonical expansions of distinguished dependence models, and the general guard-eliminating
  transfer principle from weak $\mathrm{GF}$ interpolation to $\mathrm{LFD}$ Craig interpolation.
- `FirstOrder.Language.WithAdmGuardRel`, `FirstOrder.Language.withAdmGuard`,
  `FirstOrder.Language.LFDFormula.toGFAdm`,
  `FirstOrder.Language.LFDFormula.exists_craig_interpolant_of_isDepFree`: the admissibility-guard
  language expansion $\widehat{L}_{\mathrm{adm}}$, the $A$-guarded encoding of dependence-free
  $\mathrm{LFD}$ formulas, and Craig interpolation for the dependence-free ($\mathrm{CRS}$) fragment
  of $\mathrm{LFD}$.
- `FirstOrder.Language.GFFormula.realize_comp_iff_of_surjective`,
  `FirstOrder.Language.GFFormula.exists_craig_interpolant_of_disjoint_relVocab`,
  `FirstOrder.Language.LFDFormula.exists_craig_interpolant_of_disjoint_relVocab`: surjective
  strong-pullback invariance and unconditional Boolean Craig interpolation for $\mathrm{GF}$ and
  dependence-free $\mathrm{LFD}$ formulas with disjoint relational vocabularies via direct-product
  amalgamation.
- `FirstOrder.Language.GFFormula.not_exists_interpolant_of_notMem_relVocab`,
  `FirstOrder.Language.GFFormula.not_exists_interpolant_without_shared_rel`,
  `FirstOrder.Language.LFDFormula.not_exists_interpolant_of_notMem_relVocab`,
  `FirstOrder.Language.LFDFormula.not_exists_interpolant_without_shared_rel`: sharpness of the
  shared-vocabulary condition in $\mathrm{GF}$ and $\mathrm{LFD}$.
-/

@[expose] public section

namespace FirstOrder.Language

universe u u' v v' w w' z z'

/-! ### Guard Relational Vocabulary and Interpolant Predicates -/

namespace GFFormula

variable {L : Language.{u, v}} {Var : Type w}

/-- The set of relation symbols (bundled with arity) occurring as atomic guards in guarded
existential quantifiers `existsGuarded Y G φ` inside a $\mathrm{GF}$ formula. -/
def guardVocab : GFFormula L Var → Set (Σ n, L.Relations n)
  | .top => ∅
  | .rel _ _ => ∅
  | .not φ => φ.guardVocab
  | .and φ ψ => φ.guardVocab ∪ ψ.guardVocab
  | .existsGuarded _ G φ => {⟨G.n, G.R⟩} ∪ φ.guardVocab

@[simp, grind =] theorem guardVocab_top : (.top : GFFormula L Var).guardVocab = ∅ := rfl

@[simp, grind =] theorem guardVocab_rel {n : ℕ} (R : L.Relations n) (ts : Fin n → Var) :
    (rel R ts).guardVocab = ∅ := rfl

@[simp, grind =] theorem guardVocab_not (φ : GFFormula L Var) :
    (not φ).guardVocab = φ.guardVocab := rfl

@[simp, grind =] theorem guardVocab_and (φ ψ : GFFormula L Var) :
    (and φ ψ).guardVocab = φ.guardVocab ∪ ψ.guardVocab := rfl

@[simp, grind =] theorem guardVocab_existsGuarded (Y : Finset Var) (G : GFGuard L Var)
    (φ : GFFormula L Var) :
    (existsGuarded Y G φ).guardVocab = {⟨G.n, G.R⟩} ∪ φ.guardVocab := rfl

@[simp, grind =] theorem guardVocab_bot : (bot : GFFormula L Var).guardVocab = ∅ := by
  rw [bot_def, guardVocab_not, guardVocab_top]

@[simp, grind =] theorem guardVocab_or (φ ψ : GFFormula L Var) :
    (φ.or ψ).guardVocab = φ.guardVocab ∪ ψ.guardVocab := by
  rw [or_def, guardVocab_not, guardVocab_and, guardVocab_not, guardVocab_not]

@[simp, grind =] theorem guardVocab_imp (φ ψ : GFFormula L Var) :
    (φ.imp ψ).guardVocab = φ.guardVocab ∪ ψ.guardVocab := by
  rw [imp_def, guardVocab_not, guardVocab_and, guardVocab_not]

@[simp, grind =] theorem guardVocab_forallGuarded (Y : Finset Var) (G : GFGuard L Var)
    (φ : GFFormula L Var) :
    (forallGuarded Y G φ).guardVocab = {⟨G.n, G.R⟩} ∪ φ.guardVocab := by
  rw [forallGuarded_def, guardVocab_not, guardVocab_existsGuarded,
    guardVocab_not]

@[simp, grind =] theorem relVocab_bot : (bot : GFFormula L Var).relVocab = ∅ := by
  rw [bot_def, relVocab_not, relVocab_top]

@[simp, grind =] theorem relVocab_or (φ ψ : GFFormula L Var) :
    (φ.or ψ).relVocab = φ.relVocab ∪ ψ.relVocab := by
  rw [or_def, relVocab_not, relVocab_and, relVocab_not, relVocab_not]

@[simp, grind =] theorem relVocab_imp (φ ψ : GFFormula L Var) :
    (φ.imp ψ).relVocab = φ.relVocab ∪ ψ.relVocab := by
  rw [imp_def, relVocab_not, relVocab_and, relVocab_not]

@[simp, grind =] theorem relVocab_forallGuarded (Y : Finset Var) (G : GFGuard L Var)
    (φ : GFFormula L Var) :
    (forallGuarded Y G φ).relVocab = {⟨G.n, G.R⟩} ∪ φ.relVocab := by
  rw [forallGuarded_def, relVocab_not, relVocab_existsGuarded, relVocab_not]

variable [DecidableEq Var] in
@[simp] theorem wellGuarded_bot : (bot : GFFormula L Var).WellGuarded := by
  rw [bot_def, wellGuarded_not]; exact wellGuarded_top

variable [DecidableEq Var] in
@[simp, grind =] theorem wellGuarded_or (φ ψ : GFFormula L Var) :
    (φ.or ψ).WellGuarded ↔ φ.WellGuarded ∧ ψ.WellGuarded := by
  rw [or_def, wellGuarded_not, wellGuarded_and, wellGuarded_not, wellGuarded_not]

variable [DecidableEq Var] in
@[simp, grind =] theorem wellGuarded_imp (φ ψ : GFFormula L Var) :
    (φ.imp ψ).WellGuarded ↔ φ.WellGuarded ∧ ψ.WellGuarded := by
  rw [imp_def, wellGuarded_not, wellGuarded_and, wellGuarded_not]

variable [DecidableEq Var] in
@[simp, grind =] theorem wellGuarded_forallGuarded (Y : Finset Var) (G : GFGuard L Var)
    (φ : GFFormula L Var) :
    (forallGuarded Y G φ).WellGuarded ↔
      φ.freeVars ⊆ G.vars ∧ Y ⊆ G.vars ∧ φ.WellGuarded := by
  rw [forallGuarded_def, wellGuarded_not, wellGuarded_existsGuarded, freeVars_not,
    wellGuarded_not]

/-- Every relation symbol occurring in a guard position of a $\mathrm{GF}$ formula $\varphi$ belongs
to the full relational vocabulary `φ.relVocab`. -/
theorem guardVocab_subset_relVocab (φ : GFFormula L Var) : φ.guardVocab ⊆ φ.relVocab := by
  induction φ with
  | top | rel _ _ => exact Set.empty_subset _
  | not φ ih => exact ih
  | and φ ψ ihφ ihψ => exact Set.union_subset_union ihφ ihψ
  | existsGuarded _ _ _ ih => exact Set.union_subset_union Set.Subset.rfl ih

variable [DecidableEq Var]

/-- A $\mathrm{GF}$ formula $\chi$ is a *weak Craig interpolant* for an implication
$\varphi \models_{\mathrm{GF}} \psi$ if $\chi$ is well-guarded,
$\varphi \models_{\mathrm{GF}} \chi$, $\chi \models_{\mathrm{GF}} \psi$, the free variables of
$\chi$ lie in $\varphi.\mathrm{freeVars} \cap \psi.\mathrm{freeVars}$, and every relation symbol
occurring in $\chi$ belongs either to the shared relational vocabulary
$\varphi.\mathrm{relVocab} \cap \psi.\mathrm{relVocab}$ or to the guard vocabulary
$\varphi.\mathrm{guardVocab} \cup \psi.\mathrm{guardVocab}$. -/
def IsWeakCraigInterpolant (φ ψ χ : GFFormula L Var) : Prop :=
  χ.WellGuarded ∧ φ.Entails χ ∧ χ.Entails ψ ∧
    χ.freeVars ⊆ φ.freeVars ∩ ψ.freeVars ∧
      χ.relVocab ⊆ (φ.relVocab ∩ ψ.relVocab) ∪ φ.guardVocab ∪ ψ.guardVocab

theorem isWeakCraigInterpolant_def (φ ψ χ : GFFormula L Var) :
    IsWeakCraigInterpolant φ ψ χ ↔
      χ.WellGuarded ∧ φ.Entails χ ∧ χ.Entails ψ ∧
        χ.freeVars ⊆ φ.freeVars ∩ ψ.freeVars ∧
          χ.relVocab ⊆ (φ.relVocab ∩ ψ.relVocab) ∪ φ.guardVocab ∪ ψ.guardVocab := Iff.rfl

@[simp, grind =]
theorem isWeakCraigInterpolant_iff (φ ψ χ : GFFormula L Var) :
    IsWeakCraigInterpolant φ ψ χ ↔
      χ.WellGuarded ∧ φ.Entails χ ∧ χ.Entails ψ ∧
        χ.freeVars ⊆ φ.freeVars ∩ ψ.freeVars ∧
          χ.relVocab ⊆ (φ.relVocab ∩ ψ.relVocab) ∪ φ.guardVocab ∪ ψ.guardVocab := Iff.rfl

/-- A $\mathrm{GF}$ formula $\chi$ is a *full Craig interpolant* for an implication
$\varphi \models_{\mathrm{GF}} \psi$ if $\chi$ is well-guarded,
$\varphi \models_{\mathrm{GF}} \chi$, $\chi \models_{\mathrm{GF}} \psi$,
$\chi.\mathrm{freeVars} \subseteq \varphi.\mathrm{freeVars} \cap \psi.\mathrm{freeVars}$, and
$\chi.\mathrm{relVocab} \subseteq \varphi.\mathrm{relVocab} \cap \psi.\mathrm{relVocab}$. -/
def IsCraigInterpolant (φ ψ χ : GFFormula L Var) : Prop :=
  χ.WellGuarded ∧ φ.Entails χ ∧ χ.Entails ψ ∧
    χ.freeVars ⊆ φ.freeVars ∩ ψ.freeVars ∧
      χ.relVocab ⊆ φ.relVocab ∩ ψ.relVocab

theorem isCraigInterpolant_def (φ ψ χ : GFFormula L Var) :
    IsCraigInterpolant φ ψ χ ↔
      χ.WellGuarded ∧ φ.Entails χ ∧ χ.Entails ψ ∧
        χ.freeVars ⊆ φ.freeVars ∩ ψ.freeVars ∧
          χ.relVocab ⊆ φ.relVocab ∩ ψ.relVocab := Iff.rfl

@[simp, grind =]
theorem isCraigInterpolant_iff (φ ψ χ : GFFormula L Var) :
    IsCraigInterpolant φ ψ χ ↔
      χ.WellGuarded ∧ φ.Entails χ ∧ χ.Entails ψ ∧
        χ.freeVars ⊆ φ.freeVars ∩ ψ.freeVars ∧
          χ.relVocab ⊆ φ.relVocab ∩ ψ.relVocab := Iff.rfl

/-- Every full Craig interpolant in $\mathrm{GF}$ is a weak Craig interpolant. -/
theorem IsCraigInterpolant.isWeakCraigInterpolant {φ ψ χ : GFFormula L Var}
    (h : IsCraigInterpolant φ ψ χ) : IsWeakCraigInterpolant φ ψ χ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
    h.2.2.2.2.trans (Set.subset_union_left.trans Set.subset_union_left)⟩

end GFFormula

namespace LFDFormula

variable {L : Language.{u, v}} {V : Type w}

/-- An $\mathrm{LFD}$ formula $\vartheta$ is a *relational Craig interpolant* for an implication
$\varphi \models_{\mathrm{LFD}} \psi$ if $\varphi \models_{\mathrm{LFD}} \vartheta$,
$\vartheta \models_{\mathrm{LFD}} \psi$, and
$\vartheta.\mathrm{relVocab} \subseteq \varphi.\mathrm{relVocab} \cap \psi.\mathrm{relVocab}$. -/
def IsRelCraigInterpolant (φ ψ ϑ : LFDFormula L V) : Prop :=
  φ.Entails ϑ ∧ ϑ.Entails ψ ∧ ϑ.relVocab ⊆ φ.relVocab ∩ ψ.relVocab

theorem isRelCraigInterpolant_def (φ ψ ϑ : LFDFormula L V) :
    IsRelCraigInterpolant φ ψ ϑ ↔
      φ.Entails ϑ ∧ ϑ.Entails ψ ∧ ϑ.relVocab ⊆ φ.relVocab ∩ ψ.relVocab := Iff.rfl

@[simp, grind =]
theorem isRelCraigInterpolant_iff (φ ψ ϑ : LFDFormula L V) :
    IsRelCraigInterpolant φ ψ ϑ ↔
      φ.Entails ϑ ∧ ϑ.Entails ψ ∧ ϑ.relVocab ⊆ φ.relVocab ∩ ψ.relVocab := Iff.rfl

variable [DecidableEq V]

/-- An $\mathrm{LFD}$ formula $\vartheta$ is a *Craig interpolant* for an implication
$\varphi \models_{\mathrm{LFD}} \psi$ if $\varphi \models_{\mathrm{LFD}} \vartheta$,
$\vartheta \models_{\mathrm{LFD}} \psi$,
$\vartheta.\mathrm{freeVars} \subseteq \varphi.\mathrm{freeVars} \cap \psi.\mathrm{freeVars}$, and
$\vartheta.\mathrm{relVocab} \subseteq \varphi.\mathrm{relVocab} \cap \psi.\mathrm{relVocab}$. -/
def IsCraigInterpolant (φ ψ ϑ : LFDFormula L V) : Prop :=
  φ.Entails ϑ ∧ ϑ.Entails ψ ∧
    ϑ.freeVars ⊆ φ.freeVars ∩ ψ.freeVars ∧
      ϑ.relVocab ⊆ φ.relVocab ∩ ψ.relVocab

theorem isCraigInterpolant_def (φ ψ ϑ : LFDFormula L V) :
    IsCraigInterpolant φ ψ ϑ ↔
      φ.Entails ϑ ∧ ϑ.Entails ψ ∧
        ϑ.freeVars ⊆ φ.freeVars ∩ ψ.freeVars ∧
          ϑ.relVocab ⊆ φ.relVocab ∩ ψ.relVocab := Iff.rfl

@[simp, grind =]
theorem isCraigInterpolant_iff (φ ψ ϑ : LFDFormula L V) :
    IsCraigInterpolant φ ψ ϑ ↔
      φ.Entails ϑ ∧ ϑ.Entails ψ ∧
        ϑ.freeVars ⊆ φ.freeVars ∩ ψ.freeVars ∧
          ϑ.relVocab ⊆ φ.relVocab ∩ ψ.relVocab := Iff.rfl

/-- Every full Craig interpolant in $\mathrm{LFD}$ is a relational Craig interpolant. -/
theorem IsCraigInterpolant.isRelCraigInterpolant {φ ψ ϑ : LFDFormula L V}
    (h : IsCraigInterpolant φ ψ ϑ) : IsRelCraigInterpolant φ ψ ϑ :=
  ⟨h.1, h.2.1, h.2.2.2⟩

end LFDFormula

/-! ### Weak Craig Interpolation Predicate for the Guarded Fragment -/

namespace GFFormula

/-- A first-order language $L$ and variable type `Var` satisfy **Weak Craig Interpolation for the
Guarded Fragment** if every valid implication $\varphi \models_{\mathrm{GF}} \psi$ between
well-guarded $\mathrm{GF}$ formulas admits a weak Craig interpolant $\chi$ satisfying
`IsWeakCraigInterpolant φ ψ χ`. -/
def HasWeakCraigInterpolation (L : Language.{u, v}) (Var : Type w) [DecidableEq Var] : Prop :=
  ∀ (φ ψ : GFFormula L Var), φ.WellGuarded → ψ.WellGuarded → φ.Entails ψ →
    ∃ χ : GFFormula L Var, IsWeakCraigInterpolant φ ψ χ

theorem hasWeakCraigInterpolation_def (L : Language.{u, v}) (Var : Type w) [DecidableEq Var] :
    HasWeakCraigInterpolation L Var ↔
      ∀ (φ ψ : GFFormula L Var), φ.WellGuarded → ψ.WellGuarded → φ.Entails ψ →
        ∃ χ : GFFormula L Var, IsWeakCraigInterpolant φ ψ χ := Iff.rfl

@[simp, grind =]
theorem hasWeakCraigInterpolation_iff (L : Language.{u, v}) (Var : Type w) [DecidableEq Var] :
    HasWeakCraigInterpolation L Var ↔
      ∀ (φ ψ : GFFormula L Var), φ.WellGuarded → ψ.WellGuarded → φ.Entails ψ →
        ∃ χ : GFFormula L Var, IsWeakCraigInterpolant φ ψ χ := Iff.rfl

/-- **Weak Craig Interpolation with a Common Guard Vocabulary**: under
`HasWeakCraigInterpolation L Var`, if all guard relations of well-guarded $\mathrm{GF}$ formulas
$\varphi$ and $\psi$ belong to a set $G_0$ of relation symbols and
$\varphi \models_{\mathrm{GF}} \psi$, then there exists a well-guarded interpolant $\chi$ whose
relational vocabulary outside $G_0$ is contained in
$\varphi.\mathrm{relVocab} \cap \psi.\mathrm{relVocab}$. -/
theorem HasWeakCraigInterpolation.exists_universal_guard_interpolant
    {L : Language.{u, v}} {Var : Type w} [DecidableEq Var]
    (hWeak : HasWeakCraigInterpolation L Var)
    {φ ψ : GFFormula L Var} {G₀ : Set (Σ n, L.Relations n)}
    (hφ : φ.WellGuarded) (hψ : ψ.WellGuarded)
    (hGφ : φ.guardVocab ⊆ G₀) (hGψ : ψ.guardVocab ⊆ G₀)
    (hImp : φ.Entails ψ) :
    ∃ χ : GFFormula L Var,
      χ.WellGuarded ∧ φ.Entails χ ∧ χ.Entails ψ ∧
        χ.freeVars ⊆ φ.freeVars ∩ ψ.freeVars ∧
          χ.relVocab ⊆ (φ.relVocab ∩ ψ.relVocab) ∪ G₀ := by
  obtain ⟨χ, hχ, hφχ, hχψ, hFree, hRel⟩ := hWeak φ ψ hφ hψ hImp
  refine ⟨χ, hχ, hφχ, hχψ, hFree, hRel.trans ?_⟩
  rw [Set.union_assoc]
  exact Set.union_subset_union_right _ (Set.union_subset hGφ hGψ)

/-- **Full Craig Interpolation for $\mathrm{GF}$ under Shared Guard Vocabulary**: under
`HasWeakCraigInterpolation L Var`, if all guard relations occurring in well-guarded $\mathrm{GF}$
formulas $\varphi$ and $\psi$ belong to their shared relational vocabulary
$\varphi.\mathrm{relVocab} \cap \psi.\mathrm{relVocab}$ and $\varphi \models_{\mathrm{GF}} \psi$,
then there exists a full Craig interpolant $\chi$ satisfying `IsCraigInterpolant φ ψ χ`. -/
theorem HasWeakCraigInterpolation.exists_craig_interpolant_of_guardVocab_subset
    {L : Language.{u, v}} {Var : Type w} [DecidableEq Var]
    (hWeak : HasWeakCraigInterpolation L Var)
    {φ ψ : GFFormula L Var} (hφ : φ.WellGuarded) (hψ : ψ.WellGuarded)
    (hGφ : φ.guardVocab ⊆ φ.relVocab ∩ ψ.relVocab)
    (hGψ : ψ.guardVocab ⊆ φ.relVocab ∩ ψ.relVocab)
    (hImp : φ.Entails ψ) :
    ∃ χ : GFFormula L Var, IsCraigInterpolant φ ψ χ := by
  obtain ⟨χ, hχ, hφχ, hχψ, hFree, hRel⟩ :=
    hWeak.exists_universal_guard_interpolant hφ hψ hGφ hGψ hImp
  rw [Set.union_self] at hRel
  exact ⟨χ, hχ, hφχ, hχψ, hFree, hRel⟩

end GFFormula

/-! ### Generalized Translation $\widehat{\tau}_\rho$ (`GFFormula.toLFDWith`), Equivalence on
Distinguished Models, and Guard-Eliminating Transfer to $\mathrm{LFD}$ -/

namespace LFDFormula

variable {L : Language.{u, v}} {V : Type w}

/-- The relational vocabulary of a finite disjunction `bigOr l` is contained in $S$ whenever every
disjunct in `l` has relational vocabulary contained in $S$. -/
theorem relVocab_bigOr_subset {l : List (LFDFormula L V)} {S : Set (Σ n, L.Relations n)}
    (h : ∀ φ ∈ l, φ.relVocab ⊆ S) : (bigOr l).relVocab ⊆ S := by
  induction l with
  | nil => simp
  | cons φ l ih =>
    simp only [bigOr_cons, relVocab_or]
    exact Set.union_subset (h φ List.mem_cons_self)
      (ih fun ψ hψ ↦ h ψ (List.mem_cons_of_mem φ hψ))

/-- The relational vocabulary of an indexed finite disjunction `finsetOr A f` is contained in $S$
whenever every disjunct `f i` for $i \in A$ has relational vocabulary contained in $S$. -/
theorem relVocab_finsetOr_subset {ι : Type*} {A : Finset ι} {f : ι → LFDFormula L V}
    {S : Set (Σ n, L.Relations n)} (h : ∀ i ∈ A, (f i).relVocab ⊆ S) :
    (finsetOr A f).relVocab ⊆ S := by
  rw [finsetOr_def]
  refine relVocab_bigOr_subset ?_
  intro φ hφ
  rcases List.mem_map.mp hφ with ⟨i, hi, rfl⟩
  exact h i (Finset.mem_toList.mp hi)

variable [DecidableEq V] in
/-- The free variables of a finite disjunction `bigOr l` are contained in $S$ whenever every
disjunct in `l` has free variables contained in $S$. -/
theorem freeVars_bigOr_subset {l : List (LFDFormula L V)} {S : Finset V}
    (h : ∀ φ ∈ l, φ.freeVars ⊆ S) : (bigOr l).freeVars ⊆ S := by
  induction l with
  | nil => simp
  | cons φ l ih =>
    simp only [bigOr_cons, freeVars_or]
    exact Finset.union_subset (h φ List.mem_cons_self)
      (ih fun ψ hψ ↦ h ψ (List.mem_cons_of_mem φ hψ))

variable [DecidableEq V] in
/-- The free variables of an indexed finite disjunction `finsetOr A f` are contained in $S$
whenever every disjunct `f i` for $i \in A$ has free variables contained in $S$. -/
theorem freeVars_finsetOr_subset {ι : Type*} {A : Finset ι} {f : ι → LFDFormula L V}
    {S : Finset V} (h : ∀ i ∈ A, (f i).freeVars ⊆ S) :
    (finsetOr A f).freeVars ⊆ S := by
  rw [finsetOr_def]
  refine freeVars_bigOr_subset ?_
  intro φ hφ
  rcases List.mem_map.mp hφ with ⟨i, hi, rfl⟩
  exact h i (Finset.mem_toList.mp hi)

end LFDFormula

namespace GFGuard

variable {L : Language.{u, v}} {L' : Language.{u', v'}} {Var : Type w'} {V : Type w}

/-- Translation of an atomic guard $G = R(x_1, \ldots, x_n)$ over an expanded language $L'$ into an
$\mathrm{LFD}$ formula over $L$ along a variable map $\rho : \mathrm{Var} \to V$ and an atomic
interpretation `atomMap`. -/
def toLFDWith (atomMap : ∀ {n : ℕ}, L'.Relations n → (Fin n → V) → LFDFormula L V)
    (ρ : Var → V) (G : GFGuard L' Var) : LFDFormula L V :=
  atomMap G.R (ρ ∘ G.ts)

theorem toLFDWith_def (atomMap : ∀ {n : ℕ}, L'.Relations n → (Fin n → V) → LFDFormula L V)
    (ρ : Var → V) (G : GFGuard L' Var) :
    G.toLFDWith atomMap ρ = atomMap G.R (ρ ∘ G.ts) := rfl

end GFGuard

namespace GFFormula

variable {L : Language.{u, v}} {L' : Language.{u', v'}} {Var : Type w'} {V : Type w} {M : Type z}
variable [DecidableEq Var] [DecidableEq V] [Fintype V]

/-- The generalized compositional translation $\widehat{\tau}_\rho : \mathrm{GF}(L') \to
\mathrm{LFD}(L)$ along a variable map $\rho : \mathrm{Var} \to V$ and an atomic translation
`atomMap` interpreting relation symbols of $L'$ as $\mathrm{LFD}$ formulas over $L$. -/
noncomputable def toLFDWith
    (atomMap : ∀ {n : ℕ}, L'.Relations n → (Fin n → V) → LFDFormula L V)
    (ρ : Var → V) : GFFormula L' Var → LFDFormula L V
  | .top => .top
  | .rel R ts => atomMap R (ρ ∘ ts)
  | .not φ => .not (φ.toLFDWith atomMap ρ)
  | .and φ ψ => .and (φ.toLFDWith atomMap ρ) (ψ.toLFDWith atomMap ρ)
  | .existsGuarded Y G φ =>
      let X := (G.vars ∪ φ.freeVars) \ Y
      LFDFormula.finsetOr Finset.univ fun f : ↥Y → V ↦
        let ρ' := extendRho ρ Y f
        LFDFormula.existsDep (X.image ρ)
          (.and (G.toLFDWith atomMap ρ') (φ.toLFDWith atomMap ρ'))

@[simp, grind =]
theorem toLFDWith_top (atomMap : ∀ {n : ℕ}, L'.Relations n → (Fin n → V) → LFDFormula L V)
    (ρ : Var → V) : (.top : GFFormula L' Var).toLFDWith atomMap ρ = .top := rfl

@[simp, grind =]
theorem toLFDWith_rel (atomMap : ∀ {n : ℕ}, L'.Relations n → (Fin n → V) → LFDFormula L V)
    (ρ : Var → V) {n : ℕ} (R : L'.Relations n) (ts : Fin n → Var) :
    (rel R ts).toLFDWith atomMap ρ = atomMap R (ρ ∘ ts) := rfl

@[simp, grind =]
theorem toLFDWith_not (atomMap : ∀ {n : ℕ}, L'.Relations n → (Fin n → V) → LFDFormula L V)
    (ρ : Var → V) (φ : GFFormula L' Var) :
    (not φ).toLFDWith atomMap ρ = .not (φ.toLFDWith atomMap ρ) := rfl

@[simp, grind =]
theorem toLFDWith_and (atomMap : ∀ {n : ℕ}, L'.Relations n → (Fin n → V) → LFDFormula L V)
    (ρ : Var → V) (φ ψ : GFFormula L' Var) :
    (and φ ψ).toLFDWith atomMap ρ = .and (φ.toLFDWith atomMap ρ) (ψ.toLFDWith atomMap ρ) := rfl

theorem toLFDWith_existsGuarded
    (atomMap : ∀ {n : ℕ}, L'.Relations n → (Fin n → V) → LFDFormula L V)
    (ρ : Var → V) (Y : Finset Var) (G : GFGuard L' Var) (φ : GFFormula L' Var) :
    (existsGuarded Y G φ).toLFDWith atomMap ρ =
      LFDFormula.finsetOr Finset.univ fun f : ↥Y → V ↦
        LFDFormula.existsDep (((G.vars ∪ φ.freeVars) \ Y).image ρ)
          (.and (G.toLFDWith atomMap (extendRho ρ Y f))
            (φ.toLFDWith atomMap (extendRho ρ Y f))) := rfl

/-- When `atomMap` maps each relation symbol $R \in L.\mathrm{Relations}\ n$ to `.rel R ts`,
`toLFDWith` agrees with the standard compositional translation `toLFD`. -/
theorem toLFDWith_rel_eq_toLFD (ρ : Var → V) (φ : GFFormula L Var) :
    φ.toLFDWith (fun R ts ↦ .rel R ts) ρ = φ.toLFD ρ := by
  induction φ generalizing ρ with
  | top | rel _ _ => rfl
  | not φ ih => simp [ih ρ]
  | and φ ψ ihφ ihψ => simp [ihφ ρ, ihψ ρ]
  | existsGuarded Y G φ ih =>
    simp only [toLFDWith_existsGuarded, toLFD_existsGuarded, GFGuard.toLFDWith_def,
      GFGuard.toLFD_def]
    congr 1; ext f; rw [ih]

/-- If every relation symbol occurring in $\varphi$ translates under `atomMap` to an $\mathrm{LFD}$
formula with relational vocabulary in $S$, then `(φ.toLFDWith atomMap ρ).relVocab ⊆ S`. -/
theorem relVocab_toLFDWith_subset
    (atomMap : ∀ {n : ℕ}, L'.Relations n → (Fin n → V) → LFDFormula L V)
    (ρ : Var → V) (φ : GFFormula L' Var) {S : Set (Σ n, L.Relations n)}
    (hAtom : ∀ {n : ℕ} (R : L'.Relations n) (ts : Fin n → V),
      ⟨n, R⟩ ∈ φ.relVocab → (atomMap R ts).relVocab ⊆ S) :
    (φ.toLFDWith atomMap ρ).relVocab ⊆ S := by
  induction φ generalizing ρ with
  | top => simp
  | rel R ts => exact hAtom R (ρ ∘ ts) (Set.mem_singleton _)
  | not φ ih => exact ih ρ hAtom
  | and φ ψ ihφ ihψ =>
    exact Set.union_subset
      (ihφ ρ fun R ts hR ↦ hAtom R ts (Set.mem_union_left _ hR))
      (ihψ ρ fun R ts hR ↦ hAtom R ts (Set.mem_union_right _ hR))
  | existsGuarded Y G φ ih =>
    rw [toLFDWith_existsGuarded]
    refine LFDFormula.relVocab_finsetOr_subset fun f _ ↦ ?_
    simp only [LFDFormula.relVocab_existsDep, LFDFormula.relVocab_and, GFGuard.toLFDWith_def]
    exact Set.union_subset
      (hAtom G.R _ (Set.mem_union_left _ (Set.mem_singleton _)))
      (ih (extendRho ρ Y f) fun R ts hR ↦ hAtom R ts (Set.mem_union_right _ hR))

/-- If every relation symbol occurring in $\varphi$ translates under `atomMap` to an $\mathrm{LFD}$
formula whose free variables lie among its argument tuple, then
`(φ.toLFDWith atomMap ρ).freeVars ⊆ φ.freeVars.image ρ`. -/
theorem freeVars_toLFDWith_subset
    (atomMap : ∀ {n : ℕ}, L'.Relations n → (Fin n → V) → LFDFormula L V)
    (ρ : Var → V) (φ : GFFormula L' Var)
    (hAtom : ∀ {n : ℕ} (R : L'.Relations n) (ts : Fin n → V),
      ⟨n, R⟩ ∈ φ.relVocab → (atomMap R ts).freeVars ⊆ Finset.univ.image ts) :
    (φ.toLFDWith atomMap ρ).freeVars ⊆ φ.freeVars.image ρ := by
  induction φ generalizing ρ with
  | top => simp
  | rel R ts =>
    simpa [Finset.image_image] using hAtom R (ρ ∘ ts) (Set.mem_singleton _)
  | not φ ih => exact ih ρ hAtom
  | and φ ψ ihφ ihψ =>
    simp only [toLFDWith_and, LFDFormula.freeVars_and, freeVars_and, Finset.image_union]
    exact Finset.union_subset_union
      (ihφ ρ fun R ts hR ↦ hAtom R ts (Set.mem_union_left _ hR))
      (ihψ ρ fun R ts hR ↦ hAtom R ts (Set.mem_union_right _ hR))
  | existsGuarded Y G φ _ =>
    rw [toLFDWith_existsGuarded, freeVars_existsGuarded]
    exact LFDFormula.freeVars_finsetOr_subset fun _ _ ↦ Finset.Subset.rfl

/-- If every relation symbol occurring in $\varphi$ translates under `atomMap` to a dependence-free
$\mathrm{LFD}$ formula, then `φ.toLFDWith atomMap ρ` is dependence-free. -/
theorem isDepFree_toLFDWith
    (atomMap : ∀ {n : ℕ}, L'.Relations n → (Fin n → V) → LFDFormula L V)
    (ρ : Var → V) (φ : GFFormula L' Var)
    (hAtom : ∀ {n : ℕ} (R : L'.Relations n) (ts : Fin n → V),
      ⟨n, R⟩ ∈ φ.relVocab → (atomMap R ts).IsDepFree) :
    (φ.toLFDWith atomMap ρ).IsDepFree := by
  induction φ generalizing ρ with
  | top => trivial
  | rel R ts => exact hAtom R (ρ ∘ ts) (Set.mem_singleton _)
  | not φ ih => exact ih ρ hAtom
  | and φ ψ ihφ ihψ =>
    exact ⟨ihφ ρ fun R ts hR ↦ hAtom R ts (Set.mem_union_left _ hR),
      ihψ ρ fun R ts hR ↦ hAtom R ts (Set.mem_union_right _ hR)⟩
  | existsGuarded Y G φ ih =>
    simp only [toLFDWith_existsGuarded, LFDFormula.isDepFree_finsetOr,
      LFDFormula.isDepFree_existsDep, LFDFormula.isDepFree_and, GFGuard.toLFDWith_def]
    exact fun f _ ↦
      ⟨hAtom G.R _ (Set.mem_union_left _ (Set.mem_singleton _)),
        ih (extendRho ρ Y f) fun R ts hR ↦ hAtom R ts (Set.mem_union_right _ hR)⟩

/-- **Equivalence Theorem for $\widehat{\tau}_\rho$ on Distinguished Dependence Models**: if
$\mathbb{M} = (M, A)$ is a distinguished dependence model over $L$ and $S'$ is an $L'$-structure on
$M$ whose atomic relations on `φ.relVocab` agree with `atomMap` along admissible assignments and
whose guard relations on `φ.guardVocab` only hold on tuples contained in the range of a single
admissible assignment, then for every well-guarded $\mathrm{GF}$ formula $\varphi$ over $L'$,
admissible assignment $s \in A$, and variable map $\rho : \mathrm{Var} \to V$,
$\mathbb{M}, s \models \widehat{\tau}_\rho(\varphi) \iff (M, S'), s \circ \rho \models \varphi$. -/
theorem realize_toLFDWith_iff [L.Structure M] (S' : L'.Structure M)
    (atomMap : ∀ {n : ℕ}, L'.Relations n → (Fin n → V) → LFDFormula L V)
    (𝕄 : DepModel L V M) (hDist : 𝕄.IsDistinguished)
    {φ : GFFormula L' Var} (hφ : φ.WellGuarded)
    (hAtom : ∀ {s : V → M}, s ∈ 𝕄.admissible →
      ∀ {n : ℕ} (R : L'.Relations n) (ts : Fin n → V),
        ⟨n, R⟩ ∈ φ.relVocab →
          ((atomMap R ts).Realize 𝕄 s ↔ @Structure.RelMap L' M S' n R (s ∘ ts)))
    (hGuard : ∀ {n : ℕ} (R : L'.Relations n) (d : Fin n → M),
      ⟨n, R⟩ ∈ φ.guardVocab → @Structure.RelMap L' M S' n R d →
        ∃ t ∈ 𝕄.admissible, ∀ i, d i ∈ Set.range t)
    {s : V → M} (hs : s ∈ 𝕄.admissible) (ρ : Var → V) :
    (φ.toLFDWith atomMap ρ).Realize 𝕄 s ↔
      @GFFormula.Realize L' Var M S' (s ∘ ρ) φ := by
  induction φ generalizing s ρ with
  | top => rfl
  | rel R ts => exact hAtom hs R (ρ ∘ ts) (Set.mem_singleton _)
  | not φ ih => exact not_congr (ih hφ hAtom hGuard hs ρ)
  | and φ ψ ihφ ihψ =>
    exact and_congr
      (ihφ hφ.1 (fun {_} hs' {_} R ts hR ↦ hAtom hs' R ts (Set.mem_union_left _ hR))
        (fun {_} R d hR ↦ hGuard R d (Set.mem_union_left _ hR)) hs ρ)
      (ihψ hφ.2 (fun {_} hs' {_} R ts hR ↦ hAtom hs' R ts (Set.mem_union_right _ hR))
        (fun {_} R d hR ↦ hGuard R d (Set.mem_union_right _ hR)) hs ρ)
  | existsGuarded Y G φ ih =>
    rcases hφ with ⟨hφ_sub, hY_sub, hφ⟩
    let X : Finset Var := (G.vars ∪ φ.freeVars) \ Y
    rw [toLFDWith_existsGuarded, LFDFormula.realize_finsetOr,
      @GFFormula.realize_existsGuarded_iff_agreeOn L' Var M _ S' (s ∘ ρ) Y G φ]
    have hAtomG : ∀ {t : V → M}, t ∈ 𝕄.admissible → ∀ ρ' : Var → V,
        (G.toLFDWith atomMap ρ').Realize 𝕄 t ↔ @GFGuard.Realize L' Var M S' (t ∘ ρ') G :=
      fun ht ρ' ↦ hAtom ht G.R (ρ' ∘ G.ts) (Set.mem_union_left _ (Set.mem_singleton _))
    have ih' : ∀ {t : V → M}, t ∈ 𝕄.admissible → ∀ ρ' : Var → V,
        (φ.toLFDWith atomMap ρ').Realize 𝕄 t ↔ @GFFormula.Realize L' Var M S' (t ∘ ρ') φ :=
      fun ht ρ' ↦ ih hφ
        (fun {_} hs' {_} R ts hR ↦ hAtom hs' R ts (Set.mem_union_right _ hR))
        (fun {_} R d hR ↦ hGuard R d (Set.mem_union_right _ hR)) ht ρ'
    constructor
    · rintro ⟨f, _, t, ht, hAgree, hG, hφ_t⟩
      let ρ' := extendRho ρ Y f
      refine ⟨t ∘ ρ', fun z hz ↦ ?_, (hAtomG ht ρ').mp hG, (ih' ht ρ').mp hφ_t⟩
      simp [ρ', extendRho_of_notMem _ _ _ (Finset.mem_sdiff.mp hz).2,
        hAgree (ρ z) (Finset.mem_image_of_mem ρ hz)]
    · rintro ⟨g', hAgree, hG_struct, hφ_g'⟩
      obtain ⟨t, ht, hRange⟩ :=
        hGuard G.R (g' ∘ G.ts) (Set.mem_union_left _ (Set.mem_singleton _)) hG_struct
      have hG_mem : ∀ z ∈ G.vars, ∃ v : V, t v = g' z := fun z hz ↦ by
        rcases GFGuard.mem_vars.mp hz with ⟨i, rfl⟩; exact hRange i
      let f : ↥Y → V := fun y ↦ Classical.choose (hG_mem y.1 (hY_sub y.2))
      have hf : ∀ y : ↥Y, t (f y) = g' y.1 := fun y ↦
        Classical.choose_spec (hG_mem y.1 (hY_sub y.2))
      let ρ' := extendRho ρ Y f
      have hX_sub : X ⊆ G.vars := fun z hz ↦
        (Finset.mem_union.mp (Finset.mem_sdiff.mp hz).1).elim id fun h ↦ hφ_sub h
      have hst_X : ∀ z ∈ X, s (ρ z) = t (ρ z) := fun z hz ↦ by
        obtain ⟨v, hv⟩ := hG_mem z (hX_sub hz)
        have hst : s (ρ z) = t v := (hAgree z hz).trans hv.symm
        exact (hDist.eq_of_eq hs ht hst) ▸ hst
      have hAgree_t_g' : AgreeOn G.vars (t ∘ ρ') g' := fun z hzG ↦ by
        by_cases hzY : z ∈ Y
        · simp [ρ', extendRho_of_mem _ _ _ hzY, hf ⟨z, hzY⟩]
        · have hzX : z ∈ X := Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hzG, hzY⟩
          calc
            t (ρ' z) = t (ρ z) := by simp [ρ', extendRho_of_notMem _ _ _ hzY]
            _ = s (ρ z) := (hst_X z hzX).symm
            _ = g' z := hAgree z hzX
      refine ⟨f, Finset.mem_univ f, t, ht, fun v hv ↦ ?_,
        (hAtomG ht ρ').mpr ((@GFGuard.realize_congr L' Var M _ S' G (t ∘ ρ') g'
          hAgree_t_g').mpr hG_struct),
        (ih' ht ρ').mpr ((@GFFormula.realize_congr L' Var M _ S' φ (t ∘ ρ') g'
          (hAgree_t_g'.mono hφ_sub)).mpr hφ_g')⟩
      rcases Finset.mem_image.mp hv with ⟨z, hz, rfl⟩; exact hst_X z hz

end GFFormula

namespace LFDFormula

variable {L : Language.{u, v}} {L' : Language.{u', v'}} {V : Type w}
variable [DecidableEq V]

/-- **Guard-Eliminating Craig Interpolation Transfer Principle**: if an $\mathrm{LFD}$ implication
between $\varphi$ and $\psi$ is encoded as a valid $\mathrm{GF}$ implication
$\Phi \models_{\mathrm{GF}} \Psi$ over an expanded language $L'$ equipped with a back-translation
`atomMap` and a canonical model expansion `liftModel` on distinguished dependence models, and
$(L', V)$ satisfies weak Craig interpolation for $\mathrm{GF}$, then $\widehat{\tau}_{\mathrm{id}}$
produces an $\mathrm{LFD}$ relational Craig interpolant $\vartheta$ for $\varphi$ and $\psi$. -/
theorem exists_craig_interpolant_of_guarded_encoding [Finite V] [Nonempty V]
    (hWeakInterp : GFFormula.HasWeakCraigInterpolation L' V)
    {φ ψ : LFDFormula L V}
    (atomMap : ∀ {n : ℕ}, L'.Relations n → (Fin n → V) → LFDFormula L V)
    (liftModel : ∀ {M : Type w} [L.Structure M], DepModel L V M → L'.Structure M)
    {Φ Ψ : GFFormula L' V} (hΦ : Φ.WellGuarded) (hΨ : Ψ.WellGuarded)
    (hImpGF : Φ.Entails Ψ)
    (hVocab : ∀ {n : ℕ} (R : L'.Relations n) (ts : Fin n → V),
      ⟨n, R⟩ ∈ (Φ.relVocab ∩ Ψ.relVocab) ∪ Φ.guardVocab ∪ Ψ.guardVocab →
        (atomMap R ts).relVocab ⊆ φ.relVocab ∩ ψ.relVocab)
    (hAtom : ∀ {M : Type w} [L.Structure M] (𝕄 : DepModel L V M),
      𝕄.IsDistinguished → ∀ {s : V → M}, s ∈ 𝕄.admissible →
        ∀ {n : ℕ} (R : L'.Relations n) (ts : Fin n → V),
          ⟨n, R⟩ ∈ (Φ.relVocab ∩ Ψ.relVocab) ∪ Φ.guardVocab ∪ Ψ.guardVocab →
            ((atomMap R ts).Realize 𝕄 s ↔
              @Structure.RelMap L' M (liftModel 𝕄) n R (s ∘ ts)))
    (hGuard : ∀ {M : Type w} [L.Structure M] (𝕄 : DepModel L V M),
      𝕄.IsDistinguished → ∀ {n : ℕ} (R : L'.Relations n) (d : Fin n → M),
        ⟨n, R⟩ ∈ (Φ.relVocab ∩ Ψ.relVocab) ∪ Φ.guardVocab ∪ Ψ.guardVocab →
          @Structure.RelMap L' M (liftModel 𝕄) n R d →
            ∃ t ∈ 𝕄.admissible, ∀ i, d i ∈ Set.range t)
    (hFwd : ∀ {M : Type w} [L.Structure M] (𝕄 : DepModel L V M),
      𝕄.IsDistinguished → ∀ {s : V → M}, s ∈ 𝕄.admissible →
        φ.Realize 𝕄 s → @GFFormula.Realize L' V M (liftModel 𝕄) s Φ)
    (hBwd : ∀ {M : Type w} [L.Structure M] (𝕄 : DepModel L V M),
      𝕄.IsDistinguished → ∀ {s : V → M}, s ∈ 𝕄.admissible →
        @GFFormula.Realize L' V M (liftModel 𝕄) s Ψ → ψ.Realize 𝕄 s) :
    ∃ ϑ : LFDFormula L V,
      IsRelCraigInterpolant φ ψ ϑ ∧
        ((∀ {n : ℕ} (R : L'.Relations n) (ts : Fin n → V),
          ⟨n, R⟩ ∈ (Φ.relVocab ∩ Ψ.relVocab) ∪ Φ.guardVocab ∪ Ψ.guardVocab →
            (atomMap R ts).freeVars ⊆ Finset.univ.image ts) →
          ϑ.freeVars ⊆ Φ.freeVars ∩ Ψ.freeVars) ∧
        ((∀ {n : ℕ} (R : L'.Relations n) (ts : Fin n → V),
          ⟨n, R⟩ ∈ (Φ.relVocab ∩ Ψ.relVocab) ∪ Φ.guardVocab ∪ Ψ.guardVocab →
            (atomMap R ts).IsDepFree) →
          ϑ.IsDepFree) := by
  cases nonempty_fintype V
  obtain ⟨χ, hχ, hΦχ, hχΨ, hFree, hRel⟩ := hWeakInterp Φ Ψ hΦ hΨ hImpGF
  let ϑ : LFDFormula L V := χ.toLFDWith atomMap id
  have hϑ_rel : ϑ.relVocab ⊆ φ.relVocab ∩ ψ.relVocab :=
    GFFormula.relVocab_toLFDWith_subset atomMap id χ fun R ts hR ↦ hVocab R ts (hRel hR)
  have hRealizeDist : ∀ {M : Type w} [L.Structure M] (𝕄 : DepModel L V M),
      𝕄.IsDistinguished → ∀ {s : V → M}, s ∈ 𝕄.admissible →
        (ϑ.Realize 𝕄 s ↔ @GFFormula.Realize L' V M (liftModel 𝕄) s χ) :=
    fun 𝕄 hDist _ hs ↦
      GFFormula.realize_toLFDWith_iff (liftModel 𝕄) atomMap 𝕄 hDist hχ
        (fun {_} hs' {_} R ts hR ↦ hAtom 𝕄 hDist hs' R ts (hRel hR))
        (fun {_} R d hR ↦ hGuard 𝕄 hDist R d (hRel (χ.guardVocab_subset_relVocab hR)))
        hs id
  refine ⟨ϑ, ⟨?_, ?_, hϑ_rel⟩, fun hFreeAtom ↦ ?_, fun hDepFreeAtom ↦ ?_⟩
  · rw [entails_def]
    intro M _ 𝕄 s hs hφs
    let _ : L.Structure (M × V) := DepModel.liftDistinguishedStructure L V M
    have hDist : 𝕄.toDistinguished.IsDistinguished := 𝕄.isDistinguished_toDistinguished
    have hs_d : DepModel.tagAssignment s ∈ 𝕄.toDistinguished.admissible :=
      Set.mem_image_of_mem _ hs
    have hNonempty : Nonempty (M × V) := ⟨(s (Classical.arbitrary V), Classical.arbitrary V)⟩
    have hφ_d : φ.Realize 𝕄.toDistinguished (DepModel.tagAssignment s) :=
      (𝕄.realize_toDistinguished_iff s φ).mpr hφs
    have hΦ_d := hFwd 𝕄.toDistinguished hDist hs_d hφ_d
    have hχ_d := @hΦχ (M × V) (liftModel 𝕄.toDistinguished) hNonempty (DepModel.tagAssignment s)
      hΦ_d
    exact (𝕄.realize_toDistinguished_iff s ϑ).mp
      ((hRealizeDist 𝕄.toDistinguished hDist hs_d).mpr hχ_d)
  · rw [entails_def]
    intro M _ 𝕄 s hs hϑs
    let _ : L.Structure (M × V) := DepModel.liftDistinguishedStructure L V M
    have hDist : 𝕄.toDistinguished.IsDistinguished := 𝕄.isDistinguished_toDistinguished
    have hs_d : DepModel.tagAssignment s ∈ 𝕄.toDistinguished.admissible :=
      Set.mem_image_of_mem _ hs
    have hNonempty : Nonempty (M × V) := ⟨(s (Classical.arbitrary V), Classical.arbitrary V)⟩
    have hϑ_d : ϑ.Realize 𝕄.toDistinguished (DepModel.tagAssignment s) :=
      (𝕄.realize_toDistinguished_iff s ϑ).mpr hϑs
    have hχ_d := (hRealizeDist 𝕄.toDistinguished hDist hs_d).mp hϑ_d
    have hΨ_d := @hχΨ (M × V) (liftModel 𝕄.toDistinguished) hNonempty (DepModel.tagAssignment s)
      hχ_d
    exact (𝕄.realize_toDistinguished_iff s ψ).mp (hBwd 𝕄.toDistinguished hDist hs_d hΨ_d)
  · calc
      ϑ.freeVars ⊆ χ.freeVars.image id :=
        GFFormula.freeVars_toLFDWith_subset atomMap id χ fun R ts hR ↦ hFreeAtom R ts (hRel hR)
      _ = χ.freeVars := Finset.image_id
      _ ⊆ Φ.freeVars ∩ Ψ.freeVars := hFree
  · exact GFFormula.isDepFree_toLFDWith atomMap id χ fun R ts hR ↦ hDepFreeAtom R ts (hRel hR)

end LFDFormula

/-! ### Admissibility-Guard Language Expansion and Craig Interpolation for Dependence-Free
$\mathrm{LFD}$ -/

/-- Relation symbols of the guard-expanded language `L.withAdmGuard cardV`, adding a single
`cardV`-ary admissibility guard relation `adm` to the relation symbols of $L$. -/
inductive WithAdmGuardRel (L : Language.{u, v}) (cardV : ℕ) : ℕ → Type v
  /-- A relation symbol inherited from the base language $L$. -/
  | base {n : ℕ} (R : L.Relations n) : WithAdmGuardRel L cardV n
  /-- The `cardV`-ary admissibility guard relation symbol $A(v_1, \ldots, v_n)$. -/
  | adm : WithAdmGuardRel L cardV cardV

/-- The first-order language expanding $L$ by a single `cardV`-ary admissibility guard relation
symbol `adm`. -/
abbrev withAdmGuard (L : Language.{u, v}) (cardV : ℕ) : Language.{u, v} where
  Functions := L.Functions
  Relations := WithAdmGuardRel L cardV

namespace LFDFormula

variable {L : Language.{u, v}} {V : Type w} {M : Type z}
variable [Fintype V]

variable (V) in
/-- Canonical enumeration $\mathrm{Fin}\ |V| \to V$ of a finite variable type $V$. -/
noncomputable def enumVars : Fin (Fintype.card V) → V :=
  (Fintype.equivFin V).symm

variable (L V) in
/-- The universal admissibility guard $A(v_1, \ldots, v_n)$ over
`L.withAdmGuard (Fintype.card V)`. -/
noncomputable def admGFGuard :
    GFGuard (L.withAdmGuard (Fintype.card V)) V where
  n := Fintype.card V
  R := .adm
  ts := enumVars V

variable [DecidableEq V] in
@[simp, grind =]
theorem vars_admGFGuard : (admGFGuard L V).vars = Finset.univ := by
  ext v
  simp only [GFGuard.mem_vars, admGFGuard, enumVars, Finset.mem_univ, iff_true]
  exact ⟨Fintype.equivFin V v, (Fintype.equivFin V).symm_apply_apply v⟩

variable [DecidableEq V] in
/-- The $A$-guarded encoding $\mathrm{tr}_{\mathrm{adm}}(\varphi)$ of a dependence-free
$\mathrm{LFD}$ formula $\varphi$ into $\mathrm{GF}$ over `L.withAdmGuard (Fintype.card V)`. -/
noncomputable def toGFAdm : LFDFormula L V → GFFormula (L.withAdmGuard (Fintype.card V)) V
  | .top => .top
  | .rel R ts => .rel (.base R) ts
  | .dep _ _ => .top
  | .not φ => .not φ.toGFAdm
  | .and φ ψ => .and φ.toGFAdm ψ.toGFAdm
  | .existsDep X φ => .existsGuarded (Finset.univ \ X) (admGFGuard L V) φ.toGFAdm

section ToGFAdm
variable [DecidableEq V]

@[simp, grind =] theorem toGFAdm_top : (.top : LFDFormula L V).toGFAdm = .top := rfl

@[simp, grind =] theorem toGFAdm_rel {n : ℕ} (R : L.Relations n) (ts : Fin n → V) :
    (rel R ts).toGFAdm = .rel (.base R) ts := rfl

@[simp, grind =] theorem toGFAdm_not (φ : LFDFormula L V) :
    (not φ).toGFAdm = .not φ.toGFAdm := rfl

@[simp, grind =] theorem toGFAdm_and (φ ψ : LFDFormula L V) :
    (and φ ψ).toGFAdm = .and φ.toGFAdm ψ.toGFAdm := rfl

@[simp, grind =] theorem toGFAdm_existsDep (X : Finset V) (φ : LFDFormula L V) :
    (existsDep X φ).toGFAdm = .existsGuarded (Finset.univ \ X) (admGFGuard L V) φ.toGFAdm := rfl

/-- The $A$-guarded encoding `φ.toGFAdm` is always well-guarded. -/
@[simp]
theorem wellGuarded_toGFAdm (φ : LFDFormula L V) : φ.toGFAdm.WellGuarded := by
  induction φ with
  | top | rel _ _ | dep _ _ => trivial
  | not φ ih => exact ih
  | and φ ψ ihφ ihψ => exact ⟨ihφ, ihψ⟩
  | existsDep X φ ih =>
    simp [toGFAdm_existsDep, vars_admGFGuard, Finset.subset_univ, ih]

/-- For any dependence-free $\mathrm{LFD}$ formula $\varphi$, the free variables of `φ.toGFAdm`
equal `φ.freeVars`. -/
@[simp, grind =]
theorem freeVars_toGFAdm {φ : LFDFormula L V} (hφ : φ.IsDepFree) :
    φ.toGFAdm.freeVars = φ.freeVars := by
  induction φ with
  | top | rel _ _ => rfl
  | dep _ _ => exact False.elim hφ
  | not φ ih => exact ih hφ
  | and φ ψ ihφ ihψ =>
    simp only [toGFAdm_and, GFFormula.freeVars_and, freeVars_and, ihφ hφ.1, ihψ hφ.2]
  | existsDep X φ _ =>
    simp only [toGFAdm_existsDep, GFFormula.freeVars_existsGuarded, vars_admGFGuard,
      freeVars_existsDep]
    ext v; simp

/-- Every guard relation occurring in `φ.toGFAdm` is the universal admissibility guard `.adm`. -/
theorem guardVocab_toGFAdm_subset (φ : LFDFormula L V) :
    φ.toGFAdm.guardVocab ⊆ {⟨Fintype.card V, .adm⟩} := by
  induction φ with
  | top | rel _ _ | dep _ _ => exact Set.empty_subset _
  | not φ ih => exact ih
  | and φ ψ ihφ ihψ => exact Set.union_subset ihφ ihψ
  | existsDep X φ ih =>
    simp only [toGFAdm_existsDep, GFFormula.guardVocab_existsGuarded, admGFGuard]
    exact Set.union_subset Set.Subset.rfl ih

/-- Every relation symbol in `φ.toGFAdm.relVocab` is either `.adm` or `.base R` for some
$\langle n, R \rangle \in \varphi.\mathrm{relVocab}$. -/
theorem relVocab_toGFAdm_subset (φ : LFDFormula L V) :
    ∀ x ∈ φ.toGFAdm.relVocab,
      x = ⟨Fintype.card V, .adm⟩ ∨
        ∃ (n : ℕ) (R : L.Relations n), ⟨n, R⟩ ∈ φ.relVocab ∧ x = ⟨n, .base R⟩ := by
  induction φ with
  | top | dep _ _ => intro _ hx; exact False.elim hx
  | rel R ts =>
    intro x hx
    rw [toGFAdm_rel, GFFormula.relVocab_rel, Set.mem_singleton_iff] at hx
    exact Or.inr ⟨_, R, Set.mem_singleton _, hx⟩
  | not φ ih => exact ih
  | and φ ψ ihφ ihψ =>
    intro x hx
    rcases hx with hx | hx
    · rcases ihφ x hx with h | ⟨n, R, hR, rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨n, R, Set.mem_union_left _ hR, rfl⟩
    · rcases ihψ x hx with h | ⟨n, R, hR, rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨n, R, Set.mem_union_right _ hR, rfl⟩
  | existsDep X φ ih =>
    intro x hx
    rcases hx with hx | hx
    · exact Or.inl (Set.mem_singleton_iff.mp hx)
    · exact ih x hx

end ToGFAdm

/-- The base $L$-structure underlying a structure over `L.withAdmGuard cardV`. -/
@[instance_reducible]
def baseStructureOfAdm (cardV : ℕ) [S : (L.withAdmGuard cardV).Structure M] :
    L.Structure M where
  funMap := S.funMap
  RelMap R d := @Structure.RelMap (L.withAdmGuard cardV) M S _ (.base R) d

/-- The dependence model induced by a structure $M$ over `L.withAdmGuard (Fintype.card V)` and an
assignment $s_0 : V \to M$ satisfying the admissibility guard `admGFGuard L V`. -/
def depModelOfAdm [S : (L.withAdmGuard (Fintype.card V)).Structure M]
    {s₀ : V → M} (hs₀ : @GFGuard.Realize _ V M S s₀ (admGFGuard L V)) :
    @DepModel L V M (baseStructureOfAdm (Fintype.card V)) :=
  let _ : L.Structure M := baseStructureOfAdm (Fintype.card V)
  { admissible := {s : V → M | @GFGuard.Realize _ V M S s (admGFGuard L V)}
    admissible_nonempty := ⟨s₀, hs₀⟩ }

variable [DecidableEq V] in
/-- On any structure $M$ over `L.withAdmGuard (Fintype.card V)` with an admissible assignment $s_0$,
a dependence-free $\mathrm{LFD}$ formula $\varphi$ holds in `depModelOfAdm hs₀` at $s$ if and only
if `φ.toGFAdm` holds in $M$ at $s$. -/
theorem realize_depModelOfAdm_iff [S : (L.withAdmGuard (Fintype.card V)).Structure M]
    {s₀ : V → M} (hs₀ : @GFGuard.Realize _ V M S s₀ (admGFGuard L V))
    {φ : LFDFormula L V} (hφ : φ.IsDepFree) (s : V → M) :
    @LFDFormula.Realize L V M (baseStructureOfAdm (Fintype.card V)) (depModelOfAdm hs₀) s φ ↔
      @GFFormula.Realize _ V M S s φ.toGFAdm := by
  let _ : L.Structure M := baseStructureOfAdm (Fintype.card V)
  induction φ generalizing s with
  | top | rel _ _ => rfl
  | dep _ _ => exact False.elim hφ
  | not φ ih => exact not_congr (ih hφ s)
  | and φ ψ ihφ ihψ => exact and_congr (ihφ hφ.1 s) (ihψ hφ.2 s)
  | existsDep X φ ih =>
    rw [toGFAdm_existsDep,
      @LFDFormula.realize_existsDep L V M (baseStructureOfAdm (Fintype.card V)),
      @GFFormula.realize_existsGuarded _ V M S]
    refine exists_congr fun s' ↦ ?_
    have hAgree : AgreeOn X s s' ↔ ∀ z ∉ Finset.univ \ X, s' z = s z := by
      simp [agreeOn_def, eq_comm]
    rw [hAgree]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, (ih hφ s').mp h3⟩,
      fun ⟨h2, h1, h3⟩ ↦ ⟨h1, h2, (ih hφ s').mpr h3⟩⟩

/-- The canonical guard-expanded structure associated to a dependence model $\mathbb{M} = (M, A)$
over `L.withAdmGuard (Fintype.card V)`, interpreting `.base R` as in $G(\mathbb{M})$ and `.adm` as
membership in the admissible team $A$. -/
@[instance_reducible]
noncomputable def admStructure [L.Structure M] (𝕄 : DepModel L V M) :
    (L.withAdmGuard (Fintype.card V)).Structure M where
  funMap := @Structure.funMap L M _
  RelMap R d :=
    match R with
    | .base R₀ => Structure.RelMap R₀ d ∧ ∃ t ∈ 𝕄.admissible, ∀ i, d i ∈ Set.range t
    | .adm => (d ∘ Fintype.equivFin V) ∈ 𝕄.admissible

@[simp]
theorem realize_admGFGuard_admStructure [L.Structure M] (𝕄 : DepModel L V M) (s : V → M) :
    @GFGuard.Realize _ V M (admStructure 𝕄) s (admGFGuard L V) ↔ s ∈ 𝕄.admissible := by
  rw [@GFGuard.realize_def _ V M (admStructure 𝕄)]
  have hComp : (s ∘ enumVars V) ∘ Fintype.equivFin V = s :=
    funext fun v ↦ congrArg s ((Fintype.equivFin V).symm_apply_apply v)
  change ((s ∘ enumVars V) ∘ Fintype.equivFin V) ∈ 𝕄.admissible ↔ s ∈ 𝕄.admissible
  rw [hComp]

variable [DecidableEq V] in
/-- In the canonical expansion `admStructure 𝕄` of any dependence model $\mathbb{M}$, a
dependence-free $\mathrm{LFD}$ formula $\varphi$ holds in $\mathbb{M}$ at an admissible assignment
$s \in \mathbb{M}.\mathrm{admissible}$ if and only if `φ.toGFAdm` holds in `admStructure 𝕄` at
$s$. -/
theorem realize_toGFAdm_admStructure_iff [L.Structure M] (𝕄 : DepModel L V M)
    {φ : LFDFormula L V} (hφ : φ.IsDepFree) {s : V → M} (hs : s ∈ 𝕄.admissible) :
    φ.Realize 𝕄 s ↔ @GFFormula.Realize _ V M (admStructure 𝕄) s φ.toGFAdm := by
  induction φ generalizing s with
  | top => rfl
  | rel R ts =>
    exact ⟨fun h ↦ ⟨h, s, hs, fun i ↦ ⟨ts i, rfl⟩⟩, fun h ↦ h.1⟩
  | dep _ _ => exact False.elim hφ
  | not φ ih => exact not_congr (ih hφ hs)
  | and φ ψ ihφ ihψ => exact and_congr (ihφ hφ.1 hs) (ihψ hφ.2 hs)
  | existsDep X φ ih =>
    simp only [realize_existsDep, toGFAdm_existsDep, GFFormula.realize_existsGuarded,
      realize_admGFGuard_admStructure]
    refine exists_congr fun s' ↦ ?_
    have hAgree : AgreeOn X s s' ↔ ∀ z ∉ Finset.univ \ X, s' z = s z := by
      simp [agreeOn_def, eq_comm]
    rw [hAgree]
    exact ⟨fun ⟨hs', hA, hR⟩ ↦ ⟨hA, hs', (ih hφ hs').mp hR⟩,
      fun ⟨hA, hs', hR⟩ ↦ ⟨hs', hA, (ih hφ hs').mpr hR⟩⟩

/-- Atomic back-translation from `L.withAdmGuard (Fintype.card V)` to `LFDFormula L V`, mapping
`.base R` to `.rel R ts` and `.adm ts` to `.top` if `ts = enumVars V` and `.bot` otherwise. -/
noncomputable def admAtomMap {n : ℕ}
    (R : (L.withAdmGuard (Fintype.card V)).Relations n) (ts : Fin n → V) : LFDFormula L V :=
  match R with
  | .base R₀ => .rel R₀ ts
  | .adm => by classical exact if ts = enumVars V then .top else .bot

@[simp]
theorem isDepFree_admAtomMap {n : ℕ} (R : (L.withAdmGuard (Fintype.card V)).Relations n)
    (ts : Fin n → V) : (admAtomMap (L := L) R ts).IsDepFree := by
  cases R with
  | base R₀ => trivial
  | adm =>
    dsimp [admAtomMap]
    split_ifs <;> simp

theorem relVocab_admAtomMap_base {n : ℕ} (R : L.Relations n) (ts : Fin n → V) :
    (admAtomMap (L := L) (.base R) ts).relVocab = {⟨n, R⟩} := rfl

@[simp]
theorem relVocab_admAtomMap_adm (ts : Fin (Fintype.card V) → V) :
    (admAtomMap (L := L) .adm ts).relVocab = ∅ := by
  dsimp [admAtomMap]
  split_ifs <;> simp

theorem realize_admAtomMap_iff [L.Structure M] (𝕄 : DepModel L V M)
    (hDist : 𝕄.IsDistinguished) {s : V → M} (hs : s ∈ 𝕄.admissible)
    {n : ℕ} (R : (L.withAdmGuard (Fintype.card V)).Relations n) (ts : Fin n → V) :
    (admAtomMap R ts).Realize 𝕄 s ↔
      @Structure.RelMap _ M (admStructure 𝕄) n R (s ∘ ts) := by
  cases R with
  | base R₀ =>
    exact ⟨fun h ↦ ⟨h, s, hs, fun i ↦ ⟨ts i, rfl⟩⟩, fun h ↦ h.1⟩
  | adm =>
    classical
    dsimp [admAtomMap]
    split_ifs with hEq
    · subst hEq
      simp only [realize_top, true_iff]
      exact (realize_admGFGuard_admStructure 𝕄 s).mpr hs
    · simp only [realize_bot, false_iff]
      intro hMem
      apply hEq
      ext i
      have hMem' : ((s ∘ ts) ∘ Fintype.equivFin V) ∈ 𝕄.admissible := hMem
      have h1 : s (ts i) = ((s ∘ ts) ∘ Fintype.equivFin V) (enumVars V i) := by
        simp [enumVars]
      exact hDist.eq_of_eq hs hMem' h1

theorem admStructure_range_of_relMap [L.Structure M] (𝕄 : DepModel L V M)
    {n : ℕ} (R : (L.withAdmGuard (Fintype.card V)).Relations n) (d : Fin n → M)
    (hRel : @Structure.RelMap _ M (admStructure 𝕄) n R d) :
    ∃ t ∈ 𝕄.admissible, ∀ i, d i ∈ Set.range t := by
  cases R with
  | base R₀ => exact hRel.2
  | adm =>
    have hMem : (d ∘ Fintype.equivFin V) ∈ 𝕄.admissible := hRel
    exact ⟨d ∘ Fintype.equivFin V, hMem, fun i ↦ ⟨enumVars V i, by simp [enumVars]⟩⟩

end LFDFormula

namespace LFDFormula

variable {L : Language.{u, v}} {V : Type w}

/-- **Craig Interpolation for the Dependence-Free ($\mathrm{CRS}$) Fragment of $\mathrm{LFD}$**:
for any dependence-free $\mathrm{LFD}$ formulas $\varphi$ and $\psi$ over a nonempty finite variable
type $V$ such that $\varphi \models_{\mathrm{LFD}} \psi$, if weak Craig interpolation holds for
$\mathrm{GF}$ over `(L.withAdmGuard (Fintype.card V), V)`, then there exists a dependence-free
$\mathrm{LFD}$ formula $\vartheta$ such that $\varphi \models_{\mathrm{LFD}} \vartheta$,
$\vartheta \models_{\mathrm{LFD}} \psi$, and
$\vartheta.\mathrm{relVocab} \subseteq \varphi.\mathrm{relVocab} \cap \psi.\mathrm{relVocab}$. -/
theorem exists_craig_interpolant_of_isDepFree [Fintype V] [DecidableEq V] [Nonempty V]
    (hWeakInterp : GFFormula.HasWeakCraigInterpolation (L.withAdmGuard (Fintype.card V)) V)
    {φ ψ : LFDFormula L V} (hφ : φ.IsDepFree) (hψ : ψ.IsDepFree) (hImp : φ.Entails ψ) :
    ∃ ϑ : LFDFormula L V, ϑ.IsDepFree ∧ IsRelCraigInterpolant φ ψ ϑ := by
  classical
  let A_atom : GFFormula (L.withAdmGuard (Fintype.card V)) V :=
    .rel .adm (enumVars V)
  let Φ : GFFormula (L.withAdmGuard (Fintype.card V)) V :=
    .and A_atom φ.toGFAdm
  let Ψ : GFFormula (L.withAdmGuard (Fintype.card V)) V :=
    .imp A_atom ψ.toGFAdm
  have hΦ : Φ.WellGuarded := ⟨trivial, φ.wellGuarded_toGFAdm⟩
  have hΨ : Ψ.WellGuarded := by
    rw [GFFormula.wellGuarded_imp]
    exact ⟨trivial, ψ.wellGuarded_toGFAdm⟩
  have hImpGF : Φ.Entails Ψ := by
    rw [GFFormula.entails_def]
    intro N _ _ s hΦs
    rw [GFFormula.realize_and] at hΦs
    rw [GFFormula.realize_imp]
    intro _
    have hsAdm : @GFGuard.Realize _ V N _ s (admGFGuard L V) := hΦs.1
    have hφ_dep : @LFDFormula.Realize L V N (baseStructureOfAdm (Fintype.card V))
        (depModelOfAdm hsAdm) s φ :=
      (realize_depModelOfAdm_iff hsAdm hφ s).mpr hΦs.2
    have hψ_dep : @LFDFormula.Realize L V N (baseStructureOfAdm (Fintype.card V))
        (depModelOfAdm hsAdm) s ψ :=
      @hImp N (baseStructureOfAdm (Fintype.card V)) (depModelOfAdm hsAdm) s hsAdm hφ_dep
    exact (realize_depModelOfAdm_iff hsAdm hψ s).mp hψ_dep
  have hVocab : ∀ {n : ℕ} (R : (L.withAdmGuard (Fintype.card V)).Relations n) (ts : Fin n → V),
      ⟨n, R⟩ ∈ (Φ.relVocab ∩ Ψ.relVocab) ∪ Φ.guardVocab ∪ Ψ.guardVocab →
        (admAtomMap R ts).relVocab ⊆ φ.relVocab ∩ ψ.relVocab := by
    intro n R ts hMem
    cases R with
    | adm => simp
    | base R₀ =>
      rw [relVocab_admAtomMap_base, Set.singleton_subset_iff]
      have hInΦ : (⟨n, .base R₀⟩ : Σ k, (L.withAdmGuard (Fintype.card V)).Relations k) ∈
          φ.toGFAdm.relVocab ∧
        (⟨n, .base R₀⟩ : Σ k, (L.withAdmGuard (Fintype.card V)).Relations k) ∈
          ψ.toGFAdm.relVocab := by
        rcases hMem with (⟨h1, h2⟩ | hG1) | hG2
        · refine ⟨?_, ?_⟩
          · rcases h1 with hA | hφR
            · cases Set.mem_singleton_iff.mp hA
            · exact hφR
          · rw [GFFormula.relVocab_imp] at h2
            rcases h2 with hA | hψR
            · cases Set.mem_singleton_iff.mp hA
            · exact hψR
        · simp only [Φ, A_atom, GFFormula.guardVocab_and, GFFormula.guardVocab_rel,
            Set.empty_union] at hG1
          have hG := φ.guardVocab_toGFAdm_subset hG1
          cases Set.mem_singleton_iff.mp hG
        · simp only [Ψ, A_atom, GFFormula.guardVocab_imp, GFFormula.guardVocab_rel,
            Set.empty_union] at hG2
          have hG := ψ.guardVocab_toGFAdm_subset hG2
          cases Set.mem_singleton_iff.mp hG
      have hMemφ : ⟨n, R₀⟩ ∈ φ.relVocab := by
        rcases φ.relVocab_toGFAdm_subset _ hInΦ.1 with hEq | ⟨k, R₁, hR₁, hEq⟩
        · cases hEq
        · cases hEq; exact hR₁
      have hMemψ : ⟨n, R₀⟩ ∈ ψ.relVocab := by
        rcases ψ.relVocab_toGFAdm_subset _ hInΦ.2 with hEq | ⟨k, R₁, hR₁, hEq⟩
        · cases hEq
        · cases hEq; exact hR₁
      exact ⟨hMemφ, hMemψ⟩
  obtain ⟨ϑ, hRelInterp, _, hDepFree⟩ :=
    exists_craig_interpolant_of_guarded_encoding hWeakInterp admAtomMap (fun 𝕄 ↦ admStructure 𝕄)
      hΦ hΨ hImpGF hVocab
      (fun 𝕄 hDist _ hs _ R ts _ ↦ realize_admAtomMap_iff 𝕄 hDist hs R ts)
      (fun 𝕄 _ _ R d _ hRelD ↦ admStructure_range_of_relMap 𝕄 R d hRelD)
      (fun 𝕄 _ _ hs hφs ↦
        ⟨(realize_admGFGuard_admStructure 𝕄 _).mpr hs,
          (realize_toGFAdm_admStructure_iff 𝕄 hφ hs).mp hφs⟩)
      (fun 𝕄 _ _ hs hΨs ↦ by
        rw [@GFFormula.realize_imp _ V _ (admStructure 𝕄)] at hΨs
        exact (realize_toGFAdm_admStructure_iff 𝕄 hψ hs).mpr
          (hΨs ((realize_admGFGuard_admStructure 𝕄 _).mpr hs)))
  exact ⟨ϑ, hDepFree fun R ts _ ↦ isDepFree_admAtomMap R ts, hRelInterp⟩

end LFDFormula

/-! ### Unconditional Craig Interpolation for Disjoint Relational Vocabularies -/

namespace GFFormula

variable {L : Language.{u, v}} {Var : Type w}

/-- **Surjective Pullback Invariance for $\mathrm{GF}$**: if $\pi : N \to M$ is a surjective map
between carriers of $L$-structures that preserves and reflects every relation symbol in
`φ.relVocab`, then $N, h \models \varphi \iff M, \pi \circ h \models \varphi$ for every assignment
$h : \mathrm{Var} \to N$. -/
theorem realize_comp_iff_of_surjective {N : Type z} {M : Type z'}
    [L.Structure N] [L.Structure M]
    (π : N → M) (hSurj : Function.Surjective π) {φ : GFFormula L Var}
    (hRel : ∀ {n : ℕ} (R : L.Relations n) (d : Fin n → N),
      ⟨n, R⟩ ∈ φ.relVocab → (Structure.RelMap R d ↔ Structure.RelMap R (π ∘ d)))
    (h : Var → N) :
    φ.Realize h ↔ φ.Realize (π ∘ h) := by
  classical
  induction φ generalizing h with
  | top => rfl
  | rel R ts => exact hRel R (h ∘ ts) (Set.mem_singleton _)
  | not φ ih => exact not_congr (ih hRel h)
  | and φ ψ ihφ ihψ =>
    exact and_congr
      (ihφ (fun R d hR ↦ hRel R d (Set.mem_union_left _ hR)) h)
      (ihψ (fun R d hR ↦ hRel R d (Set.mem_union_right _ hR)) h)
  | existsGuarded Y G φ ih =>
    simp only [realize_existsGuarded]
    have hRelG : ∀ h' : Var → N, G.Realize h' ↔ G.Realize (π ∘ h') :=
      fun h' ↦ hRel G.R (h' ∘ G.ts) (Set.mem_union_left _ (Set.mem_singleton _))
    have ih' : ∀ h' : Var → N, φ.Realize h' ↔ φ.Realize (π ∘ h') :=
      fun h' ↦ ih (fun R d hR ↦ hRel R d (Set.mem_union_right _ hR)) h'
    constructor
    · rintro ⟨h', hh', hG, hφ⟩
      exact ⟨π ∘ h', fun z hz ↦ congrArg π (hh' z hz), (hRelG h').mp hG, (ih' h').mp hφ⟩
    · rintro ⟨g', hg', hG, hφ⟩
      let h' : Var → N := fun z ↦ if z ∈ Y then Classical.choose (hSurj (g' z)) else h z
      have hh' : ∀ z ∉ Y, h' z = h z := fun z hz ↦ by simp [h', hz]
      have hComp : π ∘ h' = g' := funext fun z ↦ by
        by_cases hz : z ∈ Y
        · simp [h', hz, Classical.choose_spec (hSurj (g' z))]
        · simp only [Function.comp_apply, h', hz, ↓reduceIte]
          exact (hg' z hz).symm
      refine ⟨h', hh', (hRelG h').mpr ?_, (ih' h').mpr ?_⟩
      · rwa [hComp]
      · rwa [hComp]

/-- **Unconditional Craig Interpolation for $\mathrm{GF}$ Formulas with Disjoint Relational
Vocabularies**: for any $\mathrm{GF}$ formulas $\varphi$ and $\psi$ with disjoint relational
vocabularies (`Disjoint φ.relVocab ψ.relVocab`) such that $\varphi \models_{\mathrm{GF}} \psi$,
there exists a constant Boolean Craig interpolant $\chi \in \{\top, \bot\}$ satisfying
`IsCraigInterpolant φ ψ χ`. -/
theorem exists_craig_interpolant_of_disjoint_relVocab [DecidableEq Var]
    {φ ψ : GFFormula L Var} (hDisj : Disjoint φ.relVocab ψ.relVocab) (hImp : φ.Entails ψ) :
    ∃ χ : GFFormula L Var, (χ = .top ∨ χ = .bot) ∧ IsCraigInterpolant φ ψ χ := by
  classical
  by_cases hSat : φ.IsSatisfiable
  · rcases (isSatisfiable_def φ).mp hSat with ⟨M₁, _, _, g₁, hg₁⟩
    refine ⟨.top, Or.inl rfl, wellGuarded_top, ?_, ?_, by simp, by simp⟩
    · rw [entails_def]; intro _ _ _ _ _; trivial
    · rw [entails_def]
      intro M₂ _ _ g₂ _
      let S₁₂ : L.Structure (M₁ × M₂) := {
        funMap := fun f d ↦
          (Structure.funMap f (Prod.fst ∘ d), Structure.funMap f (Prod.snd ∘ d))
        RelMap := fun {n} R d ↦
          if (⟨n, R⟩ : Σ k, L.Relations k) ∈ φ.relVocab then
            @Structure.RelMap L M₁ _ n R (Prod.fst ∘ d)
          else
            @Structure.RelMap L M₂ _ n R (Prod.snd ∘ d)
      }
      have hSurj₁ : Function.Surjective (Prod.fst : M₁ × M₂ → M₁) :=
        fun a ↦ ⟨(a, Classical.arbitrary M₂), rfl⟩
      have hSurj₂ : Function.Surjective (Prod.snd : M₁ × M₂ → M₂) :=
        fun b ↦ ⟨(Classical.arbitrary M₁, b), rfl⟩
      let h : Var → M₁ × M₂ := fun v ↦ (g₁ v, g₂ v)
      have hφ₁₂ : @GFFormula.Realize L Var (M₁ × M₂) S₁₂ h φ := by
        have hIff := @realize_comp_iff_of_surjective L Var (M₁ × M₂) M₁ S₁₂ _
          Prod.fst hSurj₁ φ (fun R d hR ↦ by
            change (if (⟨_, R⟩ : Σ k, L.Relations k) ∈ φ.relVocab then _ else _) ↔ _
            simp only [hR, ↓reduceIte]) h
        exact hIff.mpr hg₁
      have hψ₁₂ : @GFFormula.Realize L Var (M₁ × M₂) S₁₂ h ψ := by
        rw [entails_def] at hImp
        exact @hImp (M₁ × M₂) S₁₂ inferInstance h hφ₁₂
      have hIff₂ := @realize_comp_iff_of_surjective L Var (M₁ × M₂) M₂ S₁₂ _
        Prod.snd hSurj₂ ψ (fun R d hR ↦ by
          have hNotMem : (⟨_, R⟩ : Σ k, L.Relations k) ∉ φ.relVocab :=
            Set.disjoint_right.mp hDisj hR
          change (if (⟨_, R⟩ : Σ k, L.Relations k) ∈ φ.relVocab then _ else _) ↔ _
          simp only [hNotMem, ↓reduceIte]) h
      exact hIff₂.mp hψ₁₂
  · refine ⟨.bot, Or.inr rfl, wellGuarded_bot, ?_, ?_, by simp, by simp⟩
    · rw [entails_def]
      intro M _ _ g hφg
      exact False.elim (hSat ((isSatisfiable_def φ).mpr ⟨M, inferInstance, inferInstance, g, hφg⟩))
    · rw [entails_def]
      intro _ _ _ g hbot
      exact False.elim (realize_bot g hbot)

end GFFormula

namespace LFDFormula

variable {L : Language.{u, v}} {V : Type w}

/-- Product dependence model on $M_1 \times M_2$ whose admissible assignments project to admissible
assignments in $\mathbb{M}_1$ and $\mathbb{M}_2$. -/
def prodDepModel {M₁ : Type z} {M₂ : Type z'} [L.Structure M₁] [L.Structure M₂]
    [S₁₂ : L.Structure (M₁ × M₂)] (𝕄₁ : DepModel L V M₁) (𝕄₂ : DepModel L V M₂) :
    @DepModel L V (M₁ × M₂) S₁₂ where
  admissible := {s : V → M₁ × M₂ |
    (Prod.fst ∘ s) ∈ 𝕄₁.admissible ∧ (Prod.snd ∘ s) ∈ 𝕄₂.admissible}
  admissible_nonempty := by
    rcases 𝕄₁.admissible_nonempty with ⟨s₁, hs₁⟩
    rcases 𝕄₂.admissible_nonempty with ⟨s₂, hs₂⟩
    exact ⟨fun v ↦ (s₁ v, s₂ v), hs₁, hs₂⟩

/-- Invariance of dependence-free $\mathrm{LFD}$ satisfaction under the first projection from
`prodDepModel 𝕄₁ 𝕄₂` onto `𝕄₁`. -/
theorem realize_prodDepModel_fst_iff {M₁ : Type z} {M₂ : Type z'}
    [L.Structure M₁] [L.Structure M₂] [S₁₂ : L.Structure (M₁ × M₂)]
    (𝕄₁ : DepModel L V M₁) (𝕄₂ : DepModel L V M₂)
    {φ : LFDFormula L V} (hφ : φ.IsDepFree)
    (hRel : ∀ {n : ℕ} (R : L.Relations n) (d : Fin n → M₁ × M₂),
      ⟨n, R⟩ ∈ φ.relVocab →
        (@Structure.RelMap L (M₁ × M₂) S₁₂ n R d ↔ Structure.RelMap R (Prod.fst ∘ d)))
    {s : V → M₁ × M₂} (hs₂ : (Prod.snd ∘ s) ∈ 𝕄₂.admissible) :
    @LFDFormula.Realize L V (M₁ × M₂) S₁₂ (prodDepModel 𝕄₁ 𝕄₂) s φ ↔
      φ.Realize 𝕄₁ (Prod.fst ∘ s) := by
  induction φ generalizing s with
  | top => rfl
  | rel R ts => exact hRel R (s ∘ ts) (Set.mem_singleton _)
  | dep _ _ => exact False.elim hφ
  | not φ ih => exact not_congr (ih hφ hRel hs₂)
  | and φ ψ ihφ ihψ =>
    exact and_congr
      (ihφ hφ.1 (fun R d hR ↦ hRel R d (Set.mem_union_left _ hR)) hs₂)
      (ihψ hφ.2 (fun R d hR ↦ hRel R d (Set.mem_union_right _ hR)) hs₂)
  | existsDep X φ ih =>
    simp only [realize_existsDep, prodDepModel]
    have ih' : ∀ {s' : V → M₁ × M₂}, (Prod.snd ∘ s') ∈ 𝕄₂.admissible →
        (@LFDFormula.Realize L V (M₁ × M₂) S₁₂ (prodDepModel 𝕄₁ 𝕄₂) s' φ ↔
          φ.Realize 𝕄₁ (Prod.fst ∘ s')) :=
      fun hs₂' ↦ ih hφ hRel hs₂'
    constructor
    · rintro ⟨s', ⟨hs₁', hs₂'⟩, hAgree, hφs'⟩
      exact ⟨Prod.fst ∘ s', hs₁', fun v hv ↦ congrArg Prod.fst (hAgree v hv),
        (ih' hs₂').mp hφs'⟩
    · rintro ⟨s₁', hs₁', hAgree, hφs₁'⟩
      let s' : V → M₁ × M₂ := fun v ↦ (s₁' v, (s v).2)
      refine ⟨s', ⟨hs₁', hs₂⟩, fun v hv ↦ Prod.ext (hAgree v hv) rfl, (@ih' s' hs₂).mpr hφs₁'⟩

/-- Invariance of dependence-free $\mathrm{LFD}$ satisfaction under the second projection from
`prodDepModel 𝕄₁ 𝕄₂` onto `𝕄₂`. -/
theorem realize_prodDepModel_snd_iff {M₁ : Type z} {M₂ : Type z'}
    [L.Structure M₁] [L.Structure M₂] [S₁₂ : L.Structure (M₁ × M₂)]
    (𝕄₁ : DepModel L V M₁) (𝕄₂ : DepModel L V M₂)
    {φ : LFDFormula L V} (hφ : φ.IsDepFree)
    (hRel : ∀ {n : ℕ} (R : L.Relations n) (d : Fin n → M₁ × M₂),
      ⟨n, R⟩ ∈ φ.relVocab →
        (@Structure.RelMap L (M₁ × M₂) S₁₂ n R d ↔ Structure.RelMap R (Prod.snd ∘ d)))
    {s : V → M₁ × M₂} (hs₁ : (Prod.fst ∘ s) ∈ 𝕄₁.admissible) :
    @LFDFormula.Realize L V (M₁ × M₂) S₁₂ (prodDepModel 𝕄₁ 𝕄₂) s φ ↔
      φ.Realize 𝕄₂ (Prod.snd ∘ s) := by
  induction φ generalizing s with
  | top => rfl
  | rel R ts => exact hRel R (s ∘ ts) (Set.mem_singleton _)
  | dep _ _ => exact False.elim hφ
  | not φ ih => exact not_congr (ih hφ hRel hs₁)
  | and φ ψ ihφ ihψ =>
    exact and_congr
      (ihφ hφ.1 (fun R d hR ↦ hRel R d (Set.mem_union_left _ hR)) hs₁)
      (ihψ hφ.2 (fun R d hR ↦ hRel R d (Set.mem_union_right _ hR)) hs₁)
  | existsDep X φ ih =>
    simp only [realize_existsDep, prodDepModel]
    have ih' : ∀ {s' : V → M₁ × M₂}, (Prod.fst ∘ s') ∈ 𝕄₁.admissible →
        (@LFDFormula.Realize L V (M₁ × M₂) S₁₂ (prodDepModel 𝕄₁ 𝕄₂) s' φ ↔
          φ.Realize 𝕄₂ (Prod.snd ∘ s')) :=
      fun hs₁' ↦ ih hφ hRel hs₁'
    constructor
    · rintro ⟨s', ⟨hs₁', hs₂'⟩, hAgree, hφs'⟩
      exact ⟨Prod.snd ∘ s', hs₂', fun v hv ↦ congrArg Prod.snd (hAgree v hv),
        (ih' hs₁').mp hφs'⟩
    · rintro ⟨s₂', hs₂', hAgree, hφs₂'⟩
      let s' : V → M₁ × M₂ := fun v ↦ ((s v).1, s₂' v)
      refine ⟨s', ⟨hs₁, hs₂'⟩, fun v hv ↦ Prod.ext rfl (hAgree v hv), (@ih' s' hs₁).mpr hφs₂'⟩

/-- **Unconditional Craig Interpolation for Dependence-Free $\mathrm{LFD}$ Formulas with Disjoint
Relational Vocabularies**: for any dependence-free $\mathrm{LFD}$ formulas $\varphi$ and $\psi$ with
disjoint relational vocabularies (`Disjoint φ.relVocab ψ.relVocab`) such that
$\varphi \models_{\mathrm{LFD}} \psi$, there exists a constant Boolean Craig interpolant
$\vartheta \in \{\top, \bot\}$ satisfying `IsCraigInterpolant φ ψ ϑ`. -/
theorem exists_craig_interpolant_of_disjoint_relVocab [DecidableEq V]
    {φ ψ : LFDFormula L V} (hφ : φ.IsDepFree) (hψ : ψ.IsDepFree)
    (hDisj : Disjoint φ.relVocab ψ.relVocab) (hImp : φ.Entails ψ) :
    ∃ ϑ : LFDFormula L V, (ϑ = .top ∨ ϑ = .bot) ∧ IsCraigInterpolant φ ψ ϑ := by
  classical
  by_cases hSat : φ.IsSatisfiable
  · rcases (isSatisfiable_def φ).mp hSat with ⟨M₁, _, 𝕄₁, s₁, hs₁, hφ₁⟩
    refine ⟨.top, Or.inl rfl, ?_, ?_, by simp, by simp⟩
    · rw [entails_def]; intro _ _ _ _ _ _; trivial
    · rw [entails_def]
      intro M₂ _ 𝕄₂ s₂ hs₂ _
      let S₁₂ : L.Structure (M₁ × M₂) := {
        funMap := fun f d ↦
          (Structure.funMap f (Prod.fst ∘ d), Structure.funMap f (Prod.snd ∘ d))
        RelMap := fun {n} R d ↦
          if (⟨n, R⟩ : Σ k, L.Relations k) ∈ φ.relVocab then
            @Structure.RelMap L M₁ _ n R (Prod.fst ∘ d)
          else
            @Structure.RelMap L M₂ _ n R (Prod.snd ∘ d)
      }
      let s₁₂ : V → M₁ × M₂ := fun v ↦ (s₁ v, s₂ v)
      have hs₁₂ : s₁₂ ∈ (@prodDepModel L V M₁ M₂ _ _ S₁₂ 𝕄₁ 𝕄₂).admissible := ⟨hs₁, hs₂⟩
      have hφ₁₂ : @LFDFormula.Realize L V (M₁ × M₂) S₁₂
          (@prodDepModel L V M₁ M₂ _ _ S₁₂ 𝕄₁ 𝕄₂) s₁₂ φ := by
        have hIff := @realize_prodDepModel_fst_iff L V M₁ M₂ _ _ S₁₂ 𝕄₁ 𝕄₂ φ hφ
          (fun R d hR ↦ by
            change (if (⟨_, R⟩ : Σ k, L.Relations k) ∈ φ.relVocab then _ else _) ↔ _
            simp only [hR, ↓reduceIte]) s₁₂ hs₂
        exact hIff.mpr hφ₁
      have hψ₁₂ : @LFDFormula.Realize L V (M₁ × M₂) S₁₂
          (@prodDepModel L V M₁ M₂ _ _ S₁₂ 𝕄₁ 𝕄₂) s₁₂ ψ := by
        rw [entails_def] at hImp
        exact @hImp (M₁ × M₂) S₁₂ (@prodDepModel L V M₁ M₂ _ _ S₁₂ 𝕄₁ 𝕄₂) s₁₂ hs₁₂ hφ₁₂
      have hIff₂ := @realize_prodDepModel_snd_iff L V M₁ M₂ _ _ S₁₂ 𝕄₁ 𝕄₂ ψ hψ
        (fun R d hR ↦ by
          have hNotMem : (⟨_, R⟩ : Σ k, L.Relations k) ∉ φ.relVocab :=
            Set.disjoint_right.mp hDisj hR
          change (if (⟨_, R⟩ : Σ k, L.Relations k) ∈ φ.relVocab then _ else _) ↔ _
          simp only [hNotMem, ↓reduceIte]) s₁₂ hs₁
      exact hIff₂.mp hψ₁₂
  · refine ⟨.bot, Or.inr rfl, ?_, ?_, by simp, by simp⟩
    · rw [entails_def]
      intro M _ 𝕄 s hs hφs
      exact False.elim (hSat ((isSatisfiable_def φ).mpr ⟨M, inferInstance, 𝕄, s, hs, hφs⟩))
    · rw [entails_def]
      intro _ _ 𝕄 s _ hbot
      exact False.elim (realize_bot 𝕄 s hbot)

end LFDFormula

/-! ### Sharpness of the Shared-Vocabulary Condition for Interpolation -/

section Sharpness

variable {L : Language.{u, v}}

/-- Singleton $L$-structure on `PUnit` in which the single relation symbol $\langle n, R_0 \rangle$
is interpreted as `True` and all other relation symbols are interpreted as `False`. -/
@[instance_reducible]
def unitStructureTrue {n : ℕ} (R₀ : L.Relations n) : L.Structure PUnit.{w + 1} where
  funMap _ _ := PUnit.unit
  RelMap {m} Q _ := (⟨m, Q⟩ : Σ k, L.Relations k) = ⟨n, R₀⟩

/-- Singleton $L$-structure on `PUnit` in which every relation symbol is interpreted as `False`. -/
@[instance_reducible]
def unitStructureFalse (L : Language.{u, v}) : L.Structure PUnit.{w + 1} where
  funMap _ _ := PUnit.unit
  RelMap _ _ := False

namespace GFFormula

variable {Var : Type w}

/-- **Sharpness of the Shared-Vocabulary Condition in $\mathrm{GF}$**: for any $n$-ary relation
symbol $R \in L.\mathrm{Relations}\ n$ and argument tuple `ts : Fin n → Var`, the valid implication
$R(ts) \models_{\mathrm{GF}} R(ts)$ admits no intermediate $\mathrm{GF}$ formula $\chi$ with
$\langle n, R \rangle \notin \chi.\mathrm{relVocab}$ such that
$R(ts) \models_{\mathrm{GF}} \chi$ and $\chi \models_{\mathrm{GF}} R(ts)$. -/
theorem not_exists_interpolant_of_notMem_relVocab {n : ℕ} (R : L.Relations n) (ts : Fin n → Var) :
    ¬ ∃ χ : GFFormula L Var,
      ⟨n, R⟩ ∉ χ.relVocab ∧ (rel R ts).Entails χ ∧ χ.Entails (rel R ts) := by
  rintro ⟨χ, hNotMem, h1, h2⟩
  let g₀ : Var → PUnit.{w + 1} := fun _ ↦ PUnit.unit
  have hRelTrue : @GFFormula.Realize L Var PUnit.{w + 1} (unitStructureTrue R) g₀ (rel R ts) := rfl
  rw [entails_def] at h1 h2
  have hχTrue : @GFFormula.Realize L Var PUnit.{w + 1} (unitStructureTrue R) g₀ χ :=
    @h1 PUnit.{w + 1} (unitStructureTrue R) ⟨PUnit.unit⟩ g₀ hRelTrue
  have hIff : @GFFormula.Realize L Var PUnit.{w + 1} (unitStructureTrue R) g₀ χ ↔
      @GFFormula.Realize L Var PUnit.{w + 1} (unitStructureFalse L) g₀ χ :=
    @realize_comp_iff_of_surjective L Var PUnit.{w + 1} PUnit.{w + 1}
      (unitStructureTrue R) (unitStructureFalse L) id Function.surjective_id χ
      (fun Q _ hQ ↦ by
        have hNe : (⟨_, Q⟩ : Σ k, L.Relations k) ≠ ⟨n, R⟩ := fun hEq ↦ hNotMem (hEq ▸ hQ)
        exact ⟨fun h ↦ False.elim (hNe h), False.elim⟩) g₀
  have hχFalse : @GFFormula.Realize L Var PUnit.{w + 1} (unitStructureFalse L) g₀ χ :=
    hIff.mp hχTrue
  exact @h2 PUnit.{w + 1} (unitStructureFalse L) ⟨PUnit.unit⟩ g₀ hχFalse

/-- For any $n$-ary relation symbol $R \in L.\mathrm{Relations}\ n$ and tuple `ts : Fin n → Var`,
there is no vocabulary-free $\mathrm{GF}$ formula $\chi$ (`χ.relVocab = ∅`) interpolating the valid
implication $R(ts) \models_{\mathrm{GF}} R(ts)$. -/
theorem not_exists_interpolant_without_shared_rel {n : ℕ} (R : L.Relations n) (ts : Fin n → Var) :
    ¬ ∃ χ : GFFormula L Var,
      χ.relVocab = ∅ ∧ (rel R ts).Entails χ ∧ χ.Entails (rel R ts) := by
  rintro ⟨χ, hEmpty, h1, h2⟩
  exact not_exists_interpolant_of_notMem_relVocab R ts
    ⟨χ, fun hMem ↦ Set.notMem_empty _ (hEmpty ▸ hMem), h1, h2⟩

end GFFormula

namespace LFDFormula

variable {V : Type w}

/-- On `PUnit`, the full-assignment dependence models over `unitStructureTrue R` and
`unitStructureFalse L` agree on every $\mathrm{LFD}$ formula $\vartheta$ with
$\langle n, R \rangle \notin \vartheta.\mathrm{relVocab}$. -/
theorem realize_unitStructureTrue_iff_unitStructureFalse {n : ℕ} (R : L.Relations n)
    {ϑ : LFDFormula L V} (hNotMem : ⟨n, R⟩ ∉ ϑ.relVocab) (s : V → PUnit.{w + 1}) :
    @LFDFormula.Realize L V PUnit.{w + 1} (unitStructureTrue R)
      (@DepModel.ofStructure L V PUnit.{w + 1} (unitStructureTrue R) ⟨PUnit.unit⟩) s ϑ ↔
    @LFDFormula.Realize L V PUnit.{w + 1} (unitStructureFalse L)
      (@DepModel.ofStructure L V PUnit.{w + 1} (unitStructureFalse L) ⟨PUnit.unit⟩) s ϑ := by
  induction ϑ generalizing s with
  | top => rfl
  | rel Q ts =>
    have hNe : (⟨_, Q⟩ : Σ k, L.Relations k) ≠ ⟨n, R⟩ :=
      fun hEq ↦ hNotMem (hEq ▸ Set.mem_singleton _)
    exact ⟨fun h ↦ False.elim (hNe h), False.elim⟩
  | dep _ _ =>
    exact ⟨fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩
  | not φ ih => exact not_congr (ih hNotMem s)
  | and φ ψ ihφ ihψ =>
    exact and_congr
      (ihφ (fun h ↦ hNotMem (Set.mem_union_left _ h)) s)
      (ihψ (fun h ↦ hNotMem (Set.mem_union_right _ h)) s)
  | existsDep X φ ih =>
    exact exists_congr fun s' ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ih hNotMem s'

/-- **Sharpness of the Shared-Vocabulary Condition in $\mathrm{LFD}$**: for any $n$-ary relation
symbol $R \in L.\mathrm{Relations}\ n$ and argument tuple `ts : Fin n → V`, the valid implication
$R(ts) \models_{\mathrm{LFD}} R(ts)$ admits no intermediate $\mathrm{LFD}$ formula $\vartheta$ with
$\langle n, R \rangle \notin \vartheta.\mathrm{relVocab}$ such that
$R(ts) \models_{\mathrm{LFD}} \vartheta$ and $\vartheta \models_{\mathrm{LFD}} R(ts)$. -/
theorem not_exists_interpolant_of_notMem_relVocab {n : ℕ} (R : L.Relations n) (ts : Fin n → V) :
    ¬ ∃ ϑ : LFDFormula L V,
      ⟨n, R⟩ ∉ ϑ.relVocab ∧ (rel R ts).Entails ϑ ∧ ϑ.Entails (rel R ts) := by
  rintro ⟨ϑ, hNotMem, h1, h2⟩
  let s₀ : V → PUnit.{w + 1} := fun _ ↦ PUnit.unit
  let 𝕄True := @DepModel.ofStructure L V PUnit.{w + 1} (unitStructureTrue R) ⟨PUnit.unit⟩
  let 𝕄False := @DepModel.ofStructure L V PUnit.{w + 1} (unitStructureFalse L) ⟨PUnit.unit⟩
  have hRelTrue : @LFDFormula.Realize L V PUnit.{w + 1} (unitStructureTrue R) 𝕄True s₀
      (rel R ts) := rfl
  rw [entails_def] at h1 h2
  have hϑTrue : @LFDFormula.Realize L V PUnit.{w + 1} (unitStructureTrue R) 𝕄True s₀ ϑ :=
    @h1 PUnit.{w + 1} (unitStructureTrue R) 𝕄True s₀ trivial hRelTrue
  have hϑFalse : @LFDFormula.Realize L V PUnit.{w + 1} (unitStructureFalse L) 𝕄False s₀ ϑ :=
    (realize_unitStructureTrue_iff_unitStructureFalse R hNotMem s₀).mp hϑTrue
  exact @h2 PUnit.{w + 1} (unitStructureFalse L) 𝕄False s₀ trivial hϑFalse

/-- For any $n$-ary relation symbol $R \in L.\mathrm{Relations}\ n$ and tuple `ts : Fin n → V`,
there is no vocabulary-free $\mathrm{LFD}$ formula $\vartheta$ (`ϑ.relVocab = ∅`) interpolating the
valid implication $R(ts) \models_{\mathrm{LFD}} R(ts)$. -/
theorem not_exists_interpolant_without_shared_rel {n : ℕ} (R : L.Relations n) (ts : Fin n → V) :
    ¬ ∃ ϑ : LFDFormula L V,
      ϑ.relVocab = ∅ ∧ (rel R ts).Entails ϑ ∧ ϑ.Entails (rel R ts) := by
  rintro ⟨ϑ, hEmpty, h1, h2⟩
  exact not_exists_interpolant_of_notMem_relVocab R ts
    ⟨ϑ, fun hMem ↦ Set.notMem_empty _ (hEmpty ▸ hMem), h1, h2⟩

end LFDFormula

end Sharpness

end FirstOrder.Language
