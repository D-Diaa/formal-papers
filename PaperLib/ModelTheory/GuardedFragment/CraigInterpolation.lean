module

public import PaperLib.ModelTheory.GuardedFragment.Defs
public import PaperLib.ModelTheory.GuardedFragment.Interpolation
public import PaperLib.ModelTheory.Semantics.GuardedSublanguage

import PaperLib.ModelTheory.Semantics.GuardedCraigInterpolation

/-!
# Weak Craig Interpolation for the Guarded Fragment and Dependence-Free $\mathrm{LFD}$

This module develops structural variable renaming for atomic guards (`GFGuard.rename`) and
guarded-fragment formulas (`GFFormula.rename`), proves the Hoogland–Marx weak Craig interpolation
theorem for self-guarded formulas of the Guarded Fragment (`GF`) under standard Lean axioms, derives
weak interpolation for arbitrary guarded pairs and relational Craig interpolation for the
dependence-free ($\mathrm{CRS}$) fragment of the Logic of Functional Dependence ($\mathrm{LFD}$),
and establishes unconditional disjoint-vocabulary base cases and shared-vocabulary sharpness
witnesses under standard Lean axioms.

## Main declarations

- `FirstOrder.Language.GFGuard.rename`, `FirstOrder.Language.GFGuard.rename_def`,
  `FirstOrder.Language.GFGuard.vars_rename`, `FirstOrder.Language.GFGuard.realize_rename`:
  variable renaming on atomic relational guards and preservation of variable sets and satisfaction.
- `FirstOrder.Language.GFFormula.rename`, `FirstOrder.Language.GFFormula.rename_def`,
  `FirstOrder.Language.GFFormula.freeVars_rename`,
  `FirstOrder.Language.GFFormula.freeVars_rename_of_injective`,
  `FirstOrder.Language.GFFormula.wellGuarded_rename`,
  `FirstOrder.Language.GFFormula.isSelfGuarded_rename`,
  `FirstOrder.Language.GFFormula.relVocab_rename`,
  `FirstOrder.Language.GFFormula.guardVocab_rename`,
  `FirstOrder.Language.GFFormula.realize_rename_iff`,
  `FirstOrder.Language.GFFormula.entails_rename`,
  `FirstOrder.Language.GFFormula.entails_rename_of_injective`:
  structural variable renaming on $\mathrm{GF}$ formulas and invariance of well-guardedness,
  self-guardedness, vocabularies, satisfaction, and entailment under injective renaming.
- `FirstOrder.Language.GFFormula.hooglandMarx_weakCraigInterpolation`:
  the Hoogland–Marx weak Craig interpolation theorem for self-guarded $\mathrm{GF}$ formulas over
  infinite variable supplies, proved under standard Lean axioms via
  `PaperLib.ModelTheory.GuardedFragment.hooglandMarx_weakCraigInterpolation`.
- `FirstOrder.Language.GFFormula.exists_weakCraigInterpolant_of_selfGuarded_pair`,
  `FirstOrder.Language.LFDFormula.exists_relCraigInterpolant_of_isDepFree`:
  corollaries wrapping arbitrary well-guarded $\mathrm{GF}$ pairs with guards and deriving
  unconditional relational Craig interpolation for dependence-free $\mathrm{LFD}$ formulas over
  nonempty finite variable types under standard Lean axioms.
- `FirstOrder.Language.GFFormula.exists_weakCraigInterpolant_of_disjoint_relVocab`,
  `FirstOrder.Language.GFFormula.exists_craig_interpolant_of_disjoint_witness`,
  `FirstOrder.Language.GFFormula.not_exists_interpolant_without_shared_rel_witness`:
  unconditional disjoint-vocabulary interpolation base cases and shared-vocabulary sharpness
  witnesses proved under standard Lean axioms.

## References

- E. Hoogland and M. Marx, *Interpolation and Definability in Guarded Fragments*, Studia Logica
  70(3) (2002), pp. 373–409, Theorem 4.5.
- J. van Benthem, B. ten Cate, and R. Koudijs, *Local Dependence and Guarding*, arXiv:2206.06046
  (2022).
-/

public section

namespace FirstOrder.Language

universe u v w w' z

/-! ### 1. Variable Renaming for Atomic Guards and $\mathrm{GF}$ Formulas (Standard Lean Axioms) -/

section Renaming

variable {L : Language.{u, v}} {Var : Type w} {Var' : Type w'} {M : Type z}

namespace GFGuard

/-- Renaming the variables of an atomic relational guard $G = R(x_1, \ldots, x_n)$ along a
variable map $f : \mathrm{Var} \to \mathrm{Var}'$, yielding $R(f(x_1), \ldots, f(x_n))$. -/
@[expose] def rename (f : Var → Var') (G : GFGuard L Var) : GFGuard L Var' :=
  PaperLib.ModelTheory.GuardedFragment.gfGuardRename f G

/-- Definitional equation unfolding `GFGuard.rename`. -/
theorem rename_def (f : Var → Var') (G : GFGuard L Var) :
    G.rename f = ⟨G.n, G.R, f ∘ G.ts⟩ := rfl

@[simp, grind =]
theorem rename_n (f : Var → Var') (G : GFGuard L Var) : (G.rename f).n = G.n := rfl

@[simp, grind =]
theorem rename_R (f : Var → Var') (G : GFGuard L Var) : (G.rename f).R = G.R := rfl

@[simp, grind =]
theorem rename_ts (f : Var → Var') (G : GFGuard L Var) : (G.rename f).ts = f ∘ G.ts := rfl

@[simp, grind =]
theorem vars_rename [DecidableEq Var] [DecidableEq Var'] (f : Var → Var') (G : GFGuard L Var) :
    (G.rename f).vars = G.vars.image f :=
  PaperLib.ModelTheory.GuardedFragment.gfGuardRename_vars f G

@[simp, grind =]
theorem realize_rename [L.Structure M] (g : Var' → M) (f : Var → Var') (G : GFGuard L Var) :
    (G.rename f).Realize g ↔ G.Realize (g ∘ f) := by
  rw [realize_def, realize_def, rename_R, rename_ts]
  rfl

end GFGuard

namespace GFFormula

/-- Structural variable renaming along a variable map $f : \mathrm{Var} \to \mathrm{Var}'$ on
$\mathrm{GF}$ formulas. -/
def rename [DecidableEq Var'] (f : Var → Var') : GFFormula L Var → GFFormula L Var' :=
  PaperLib.ModelTheory.GuardedFragment.gfFormulaRename f

/-- Definitional equation characterizing `GFFormula.rename` by structural recursion. -/
theorem rename_def [DecidableEq Var'] (f : Var → Var') (φ : GFFormula L Var) :
    φ.rename f = match φ with
      | .top => .top
      | .rel R ts => .rel R (f ∘ ts)
      | .not φ => .not (φ.rename f)
      | .and φ ψ => .and (φ.rename f) (ψ.rename f)
      | .existsGuarded Y G φ => .existsGuarded (Y.image f) (G.rename f) (φ.rename f) := by
  cases φ with
  | top => exact PaperLib.ModelTheory.GuardedFragment.gfFormulaRename_top f
  | rel R ts => exact PaperLib.ModelTheory.GuardedFragment.gfFormulaRename_rel f R ts
  | not φ => exact PaperLib.ModelTheory.GuardedFragment.gfFormulaRename_not f φ
  | and φ ψ => exact PaperLib.ModelTheory.GuardedFragment.gfFormulaRename_and f φ ψ
  | existsGuarded Y G φ =>
    exact PaperLib.ModelTheory.GuardedFragment.gfFormulaRename_existsGuarded f Y G φ

@[simp, grind =]
theorem rename_top [DecidableEq Var'] (f : Var → Var') :
    (.top : GFFormula L Var).rename f = .top :=
  PaperLib.ModelTheory.GuardedFragment.gfFormulaRename_top f

@[simp, grind =]
theorem rename_rel [DecidableEq Var'] (f : Var → Var') {n : ℕ} (R : L.Relations n)
    (ts : Fin n → Var) : (rel R ts).rename f = .rel R (f ∘ ts) :=
  PaperLib.ModelTheory.GuardedFragment.gfFormulaRename_rel f R ts

@[simp, grind =]
theorem rename_not [DecidableEq Var'] (f : Var → Var') (φ : GFFormula L Var) :
    (not φ).rename f = .not (φ.rename f) :=
  PaperLib.ModelTheory.GuardedFragment.gfFormulaRename_not f φ

@[simp, grind =]
theorem rename_and [DecidableEq Var'] (f : Var → Var') (φ ψ : GFFormula L Var) :
    (and φ ψ).rename f = .and (φ.rename f) (ψ.rename f) :=
  PaperLib.ModelTheory.GuardedFragment.gfFormulaRename_and f φ ψ

@[simp, grind =]
theorem rename_existsGuarded [DecidableEq Var'] (f : Var → Var') (Y : Finset Var)
    (G : GFGuard L Var) (φ : GFFormula L Var) :
    (existsGuarded Y G φ).rename f = .existsGuarded (Y.image f) (G.rename f) (φ.rename f) :=
  PaperLib.ModelTheory.GuardedFragment.gfFormulaRename_existsGuarded f Y G φ

@[simp, grind =]
theorem rename_bot [DecidableEq Var'] (f : Var → Var') :
    (bot : GFFormula L Var).rename f = bot := by
  rw [bot_def, rename_not, rename_top, bot_def]

@[simp, grind =]
theorem rename_or [DecidableEq Var'] (f : Var → Var') (φ ψ : GFFormula L Var) :
    (φ.or ψ).rename f = (φ.rename f).or (ψ.rename f) := by
  rw [or_def, rename_not, rename_and, rename_not, rename_not, or_def]

@[simp, grind =]
theorem rename_imp [DecidableEq Var'] (f : Var → Var') (φ ψ : GFFormula L Var) :
    (φ.imp ψ).rename f = (φ.rename f).imp (ψ.rename f) := by
  rw [imp_def, rename_not, rename_and, rename_not, imp_def]

@[simp, grind =]
theorem rename_iff [DecidableEq Var'] (f : Var → Var') (φ ψ : GFFormula L Var) :
    (φ.iff ψ).rename f = (φ.rename f).iff (ψ.rename f) := by
  rw [iff_def, rename_and, rename_imp, rename_imp, iff_def]

@[simp, grind =]
theorem rename_forallGuarded [DecidableEq Var'] (f : Var → Var') (Y : Finset Var)
    (G : GFGuard L Var) (φ : GFFormula L Var) :
    (forallGuarded Y G φ).rename f = forallGuarded (Y.image f) (G.rename f) (φ.rename f) := by
  rw [forallGuarded_def, rename_not, rename_existsGuarded, rename_not, forallGuarded_def]

/-- Free variables of `φ.rename f` are contained in the image of `φ.freeVars` under $f$. -/
theorem freeVars_rename [DecidableEq Var] [DecidableEq Var']
    (f : Var → Var') (φ : GFFormula L Var) :
    (φ.rename f).freeVars ⊆ φ.freeVars.image f :=
  PaperLib.ModelTheory.GuardedFragment.gfFormulaRename_freeVars f φ

/-- Under an injective variable map $f$, free variables commute strictly with image under $f$. -/
@[simp]
theorem freeVars_rename_of_injective [DecidableEq Var] [DecidableEq Var']
    {f : Var → Var'} (hf : Function.Injective f) (φ : GFFormula L Var) :
    (φ.rename f).freeVars = φ.freeVars.image f :=
  PaperLib.ModelTheory.GuardedFragment.gfFormulaRename_freeVars_of_injective hf φ

/-- Well-guardedness of $\mathrm{GF}$ formulas is preserved under arbitrary variable renaming. -/
theorem wellGuarded_rename [DecidableEq Var] [DecidableEq Var']
    {f : Var → Var'} {φ : GFFormula L Var} (hφ : φ.WellGuarded) :
    (φ.rename f).WellGuarded :=
  PaperLib.ModelTheory.GuardedFragment.gfFormulaRename_wellGuarded f hφ

@[simp, grind =]
theorem isSelfGuarded_rename [DecidableEq Var'] (f : Var → Var') (φ : GFFormula L Var) :
    (φ.rename f).IsSelfGuarded ↔ φ.IsSelfGuarded :=
  PaperLib.ModelTheory.GuardedFragment.gfFormulaRename_isSelfGuarded f φ

@[simp, grind =]
theorem relVocab_rename [DecidableEq Var'] (f : Var → Var') (φ : GFFormula L Var) :
    (φ.rename f).relVocab = φ.relVocab :=
  PaperLib.ModelTheory.GuardedFragment.gfFormulaRename_relVocab f φ

@[simp, grind =]
theorem guardVocab_rename [DecidableEq Var'] (f : Var → Var') (φ : GFFormula L Var) :
    (φ.rename f).guardVocab = φ.guardVocab :=
  PaperLib.ModelTheory.GuardedFragment.gfFormulaRename_guardVocab f φ

/-- Under an injective variable renaming $f : \mathrm{Var} \to \mathrm{Var}'$, satisfaction of
`φ.rename f` at $g : \mathrm{Var}' \to M$ is equivalent to satisfaction of $\varphi$ at $g \circ f$.
Injectivity of $f$ prevents variable capture and identification of distinct bound variables. -/
theorem realize_rename_iff [DecidableEq Var'] [L.Structure M]
    {f : Var → Var'} (hf : Function.Injective f) (g : Var' → M) (φ : GFFormula L Var) :
    (φ.rename f).Realize g ↔ φ.Realize (g ∘ f) :=
  PaperLib.ModelTheory.GuardedFragment.realize_gfFormulaRename_iff hf g φ

end GFFormula

end Renaming

section EntailsRenaming

variable {L : Language.{u, v}} {Var Var' : Type w}

namespace GFFormula

/-- Injective variable renaming preserves semantic entailment between $\mathrm{GF}$ formulas. -/
theorem entails_rename [DecidableEq Var'] {f : Var → Var'} (hf : Function.Injective f)
    {φ ψ : GFFormula L Var} (h : φ.Entails ψ) : (φ.rename f).Entails (ψ.rename f) := by
  intro M _ _ g hφ
  exact (realize_rename_iff hf g ψ).mpr (h M (g ∘ f) ((realize_rename_iff hf g φ).mp hφ))

/-- Semantic entailment between $\mathrm{GF}$ formulas is invariant under injective variable
renaming. -/
theorem entails_rename_of_injective [DecidableEq Var'] {f : Var → Var'}
    (hf : Function.Injective f) {φ ψ : GFFormula L Var} :
    (φ.rename f).Entails (ψ.rename f) ↔ φ.Entails ψ := by
  classical
  refine ⟨fun h M _ _ g hφ ↦ ?_, entails_rename hf⟩
  let g' : Var' → M := fun y ↦
    if hy : ∃ x, f x = y then g (Classical.choose hy) else Classical.arbitrary M
  have hg' : g' ∘ f = g := funext fun x ↦ by
    have hx : ∃ x', f x' = f x := ⟨x, rfl⟩
    have hEq : Classical.choose hx = x := hf (Classical.choose_spec hx)
    simp [g', hx, hEq]
  have hφ' : (φ.rename f).Realize g' := (realize_rename_iff hf g' φ).mpr (hg'.symm ▸ hφ)
  have hψ' : (ψ.rename f).Realize g' := h M g' hφ'
  exact hg' ▸ (realize_rename_iff hf g' ψ).mp hψ'

end GFFormula

end EntailsRenaming

/-! ### 2. Hoogland–Marx Weak Craig Interpolation Theorem and Corollaries -/

section HooglandMarxPillar

/-- **Weak Craig Interpolation for the Guarded Fragment**: for any well-guarded, self-guarded
$\mathrm{GF}$ formulas $\varphi$ and $\psi_{\mathrm{neg}}$ over an infinite variable supply
`Var` satisfying $\varphi \models_{\mathrm{GF}} \neg \psi_{\mathrm{neg}}$, there exists a
well-guarded $\mathrm{GF}$ formula $\chi$ such that $\varphi \models_{\mathrm{GF}} \chi$,
$\chi \models_{\mathrm{GF}} \neg \psi_{\mathrm{neg}}$,
`χ.freeVars ⊆ φ.freeVars ∩ ψNeg.freeVars`, and
`χ.relVocab ⊆ (φ.relVocab ∩ ψNeg.relVocab) ∪ φ.guardVocab ∪ ψNeg.guardVocab`.

Eva Hoogland and Maarten Marx, "Interpolation and Definability in Guarded Fragments",
*Studia Logica*, Vol. 70, No. 3 (2002), pp. 373–409, Theorem 4.5.
Proved unconditionally under standard Lean axioms via
`PaperLib.ModelTheory.GuardedFragment.hooglandMarx_weakCraigInterpolation`. -/
theorem GFFormula.hooglandMarx_weakCraigInterpolation
    {L : Language.{u, v}} {Var : Type w} [DecidableEq Var] [Infinite Var]
    {φ ψNeg : GFFormula L Var}
    (hφWG : φ.WellGuarded) (hψWG : ψNeg.WellGuarded)
    (hφSelf : φ.IsSelfGuarded) (hψSelf : ψNeg.IsSelfGuarded)
    (hImp : φ.Entails (.not ψNeg)) :
    ∃ χ : GFFormula L Var, IsWeakCraigInterpolant φ (.not ψNeg) χ :=
  PaperLib.ModelTheory.GuardedFragment.hooglandMarx_weakCraigInterpolation
    hφWG hψWG hφSelf hψSelf hImp

/-- Weak Craig interpolation for any pair of well-guarded $\mathrm{GF}$ formulas $\varphi_0$ and
$\psi_0$ whose free variables are guarded by $G_1$ and $G_2$ respectively, obtained by wrapping
both formulas into self-guarded existential wrappers and applying
`GFFormula.hooglandMarx_weakCraigInterpolation`. -/
theorem GFFormula.exists_weakCraigInterpolant_of_selfGuarded_pair
    {L : Language.{u, v}} {Var : Type w} [DecidableEq Var] [Infinite Var]
    {G₁ G₂ : GFGuard L Var} {φ₀ ψ₀ : GFFormula L Var}
    (hφ₀ : φ₀.WellGuarded) (hψ₀ : ψ₀.WellGuarded)
    (hG₁ : φ₀.freeVars ⊆ G₁.vars) (hG₂ : ψ₀.freeVars ⊆ G₂.vars)
    (hImp : ∀ (M : Type w) [L.Structure M] [Nonempty M] (g : Var → M),
      G₁.Realize g → G₂.Realize g → φ₀.Realize g → ψ₀.Realize g) :
    ∃ χ : GFFormula L Var,
      IsWeakCraigInterpolant (.existsGuarded ∅ G₁ φ₀)
        (.not (.existsGuarded ∅ G₂ (.not ψ₀))) χ := by
  have hWG₁ : (GFFormula.existsGuarded ∅ G₁ φ₀).WellGuarded := by
    rw [wellGuarded_existsGuarded]
    exact ⟨hG₁, Finset.empty_subset _, hφ₀⟩
  have hWG₂ : (GFFormula.existsGuarded ∅ G₂ (.not ψ₀)).WellGuarded := by
    rw [wellGuarded_existsGuarded, freeVars_not, wellGuarded_not]
    exact ⟨hG₂, Finset.empty_subset _, hψ₀⟩
  have hEnt : (GFFormula.existsGuarded ∅ G₁ φ₀).Entails
      (.not (.existsGuarded ∅ G₂ (.not ψ₀))) := by
    intro M _ _ g h1 h2
    rw [realize_existsGuarded] at h1 h2
    rcases h1 with ⟨g₁, hg₁, hG₁', hφ₀'⟩
    rcases h2 with ⟨g₂, hg₂, hG₂', hψ₀'⟩
    have hg₁_eq : g₁ = g := funext fun z ↦ hg₁ z (Finset.notMem_empty z)
    have hg₂_eq : g₂ = g := funext fun z ↦ hg₂ z (Finset.notMem_empty z)
    rw [hg₁_eq] at hG₁' hφ₀'
    rw [hg₂_eq] at hG₂' hψ₀'
    exact hψ₀' (hImp M g hG₁' hG₂' hφ₀')
  exact hooglandMarx_weakCraigInterpolation hWG₁ hWG₂
    (isSelfGuarded_existsGuarded _ _ _) (isSelfGuarded_existsGuarded _ _ _) hEnt

/-- **Unconditional Relational Craig Interpolation for the Dependence-Free ($\mathrm{CRS}$)
Fragment of $\mathrm{LFD}$**: for any dependence-free $\mathrm{LFD}$ formulas $\varphi$ and $\psi$
over a nonempty finite variable type $V$ satisfying $\varphi \models_{\mathrm{LFD}} \psi$, there
exists a dependence-free $\mathrm{LFD}$ formula $\vartheta$ with $\varphi \models_{\mathrm{LFD}}
\vartheta$, $\vartheta \models_{\mathrm{LFD}} \psi$, and
$\vartheta.\mathrm{relVocab} \subseteq \varphi.\mathrm{relVocab} \cap \psi.\mathrm{relVocab}$. -/
theorem LFDFormula.exists_relCraigInterpolant_of_isDepFree
    {L : Language.{u, v}} {V : Type w} [Finite V] [Nonempty V]
    {φ ψ : LFDFormula L V} (hφ : φ.IsDepFree) (hψ : ψ.IsDepFree) (hImp : φ.Entails ψ) :
    ∃ ϑ : LFDFormula L V, ϑ.IsDepFree ∧ IsRelCraigInterpolant φ ψ ϑ := by
  classical
  cases nonempty_fintype V
  let L' := L.withAdmGuard (Fintype.card V)
  let G₀ : GFGuard L' V := admGFGuard L V
  let Φ₀ : GFFormula L' V := .existsGuarded ∅ G₀ φ.toGFAdm
  let ΨNeg₀ : GFFormula L' V := .existsGuarded ∅ G₀ (.not ψ.toGFAdm)
  have hWG₀₁ : Φ₀.WellGuarded := by
    rw [GFFormula.wellGuarded_existsGuarded, vars_admGFGuard]
    exact ⟨Finset.subset_univ _, Finset.empty_subset _, φ.wellGuarded_toGFAdm⟩
  have hWG₀₂ : ΨNeg₀.WellGuarded := by
    rw [GFFormula.wellGuarded_existsGuarded, vars_admGFGuard, GFFormula.freeVars_not,
      GFFormula.wellGuarded_not]
    exact ⟨Finset.subset_univ _, Finset.empty_subset _, ψ.wellGuarded_toGFAdm⟩
  have hImp₀ : Φ₀.Entails (.not ΨNeg₀) := by
    intro N S _ s hΦ hΨ
    rw [GFFormula.realize_existsGuarded] at hΦ hΨ
    rcases hΦ with ⟨s₁, hs₁, hG₁, hφ_gf⟩
    rcases hΨ with ⟨s₂, hs₂, _, hψ_gf⟩
    have hs₁_eq : s₁ = s := funext fun z ↦ hs₁ z (Finset.notMem_empty z)
    have hs₂_eq : s₂ = s := funext fun z ↦ hs₂ z (Finset.notMem_empty z)
    rw [hs₁_eq] at hG₁ hφ_gf
    rw [hs₂_eq] at hψ_gf
    have hsAdm : @GFGuard.Realize _ V N S s G₀ := hG₁
    have hφ_dep : @LFDFormula.Realize L V N (baseStructureOfAdm (Fintype.card V))
        (depModelOfAdm hsAdm) s φ :=
      (realize_depModelOfAdm_iff hsAdm hφ s).mpr hφ_gf
    have hψ_dep : @LFDFormula.Realize L V N (baseStructureOfAdm (Fintype.card V))
        (depModelOfAdm hsAdm) s ψ :=
      @hImp N (baseStructureOfAdm (Fintype.card V)) (depModelOfAdm hsAdm) s hsAdm hφ_dep
    exact hψ_gf ((realize_depModelOfAdm_iff hsAdm hψ s).mp hψ_dep)
  let inl : V → V ⊕ ℕ := Sum.inl
  have hinl : Function.Injective inl := Sum.inl_injective
  have : Infinite (V ⊕ ℕ) := Infinite.of_injective Sum.inr Sum.inr_injective
  let Φ : GFFormula L' (V ⊕ ℕ) := Φ₀.rename inl
  let ΨNeg : GFFormula L' (V ⊕ ℕ) := ΨNeg₀.rename inl
  have hImp' : Φ.Entails (.not ΨNeg) := by
    simpa only [Φ, ΨNeg, GFFormula.rename_not] using GFFormula.entails_rename hinl hImp₀
  obtain ⟨χ, hχWG, hΦχ, hχΨ, _, hχRel⟩ :=
    GFFormula.hooglandMarx_weakCraigInterpolation
      (GFFormula.wellGuarded_rename hWG₀₁) (GFFormula.wellGuarded_rename hWG₀₂)
      ((GFFormula.isSelfGuarded_rename inl Φ₀).mpr (GFFormula.isSelfGuarded_existsGuarded _ _ _))
      ((GFFormula.isSelfGuarded_rename inl ΨNeg₀).mpr (GFFormula.isSelfGuarded_existsGuarded _ _ _))
      hImp'
  let ρ₀ : V ⊕ ℕ → V := Sum.elim id (fun _ ↦ Classical.arbitrary V)
  have hρ₀ : ρ₀ ∘ inl = id := rfl
  let ϑ : LFDFormula L V := χ.toLFDWith admAtomMap ρ₀
  have hϑ_depFree : ϑ.IsDepFree :=
    GFFormula.isDepFree_toLFDWith admAtomMap ρ₀ χ fun R ts _ ↦ isDepFree_admAtomMap R ts
  have hϑ_rel : ϑ.relVocab ⊆ φ.relVocab ∩ ψ.relVocab := by
    refine GFFormula.relVocab_toLFDWith_subset admAtomMap ρ₀ χ fun {n} R ts hR ↦ ?_
    cases R with
    | adm => simp
    | base R₀ =>
      rw [relVocab_admAtomMap_base, Set.singleton_subset_iff]
      have hSub := hχRel hR
      simp only [GFFormula.relVocab_rename, GFFormula.guardVocab_rename,
        GFFormula.relVocab_not, GFFormula.guardVocab_not] at hSub
      have hInΦΨ : (⟨n, .base R₀⟩ : Σ k, L'.Relations k) ∈ φ.toGFAdm.relVocab ∧
          (⟨n, .base R₀⟩ : Σ k, L'.Relations k) ∈ ψ.toGFAdm.relVocab := by
        rcases hSub with (⟨h1, h2⟩ | hG1) | hG2
        · refine ⟨?_, ?_⟩
          · rcases h1 with hAdm | hφR
            · cases Set.mem_singleton_iff.mp hAdm
            · exact hφR
          · rcases h2 with hAdm | hψR
            · cases Set.mem_singleton_iff.mp hAdm
            · exact hψR
        · have hEq : (⟨n, .base R₀⟩ : Σ k, L'.Relations k) = ⟨Fintype.card V, .adm⟩ := by
            rcases hG1 with hEq | hG
            · exact Set.mem_singleton_iff.mp hEq
            · exact Set.mem_singleton_iff.mp (φ.guardVocab_toGFAdm_subset hG)
          cases hEq
        · have hEq : (⟨n, .base R₀⟩ : Σ k, L'.Relations k) = ⟨Fintype.card V, .adm⟩ := by
            rcases hG2 with hEq | hG
            · exact Set.mem_singleton_iff.mp hEq
            · exact Set.mem_singleton_iff.mp (ψ.guardVocab_toGFAdm_subset hG)
          cases hEq
      have hMemφ : ⟨n, R₀⟩ ∈ φ.relVocab := by
        rcases φ.relVocab_toGFAdm_subset _ hInΦΨ.1 with hEq | ⟨k, R₁, hR₁, hEq⟩
        · cases hEq
        · cases hEq; exact hR₁
      have hMemψ : ⟨n, R₀⟩ ∈ ψ.relVocab := by
        rcases ψ.relVocab_toGFAdm_subset _ hInΦΨ.2 with hEq | ⟨k, R₁, hR₁, hEq⟩
        · cases hEq
        · cases hEq; exact hR₁
      exact ⟨hMemφ, hMemψ⟩
  have hRealizeDist : ∀ {M : Type w} [L.Structure M] (𝕄 : DepModel L V M),
      𝕄.IsDistinguished → ∀ {s : V → M}, s ∈ 𝕄.admissible →
        (ϑ.Realize 𝕄 s ↔ @GFFormula.Realize L' (V ⊕ ℕ) M (admStructure 𝕄) (s ∘ ρ₀) χ) :=
    fun 𝕄 hDist _ hs ↦
      GFFormula.realize_toLFDWith_iff (admStructure 𝕄) admAtomMap 𝕄 hDist hχWG
        (fun {_} hs' {_} R ts _ ↦ realize_admAtomMap_iff 𝕄 hDist hs' R ts)
        (fun {_} R d _ hRelD ↦ admStructure_range_of_relMap 𝕄 R d hRelD)
        hs ρ₀
  refine ⟨ϑ, hϑ_depFree, ?_, ?_, hϑ_rel⟩
  · rw [entails_def]
    intro M _ 𝕄 s hs hφs
    let _ : L.Structure (M × V) := DepModel.liftDistinguishedStructure L V M
    have hDist : 𝕄.toDistinguished.IsDistinguished := 𝕄.isDistinguished_toDistinguished
    have hs_d : DepModel.tagAssignment s ∈ 𝕄.toDistinguished.admissible :=
      Set.mem_image_of_mem _ hs
    have hNonempty : Nonempty (M × V) := ⟨(s (Classical.arbitrary V), Classical.arbitrary V)⟩
    have hφ_gf : @GFFormula.Realize L' V (M × V) (admStructure 𝕄.toDistinguished)
        (DepModel.tagAssignment s) φ.toGFAdm :=
      (realize_toGFAdm_admStructure_iff 𝕄.toDistinguished hφ hs_d).mp
        ((𝕄.realize_toDistinguished_iff s φ).mpr hφs)
    have hΦ₀_d : @GFFormula.Realize L' V (M × V) (admStructure 𝕄.toDistinguished)
        (DepModel.tagAssignment s) Φ₀ :=
      ⟨DepModel.tagAssignment s, fun _ _ ↦ rfl,
        (realize_admGFGuard_admStructure 𝕄.toDistinguished _).mpr hs_d, hφ_gf⟩
    have hΦ_d : @GFFormula.Realize L' (V ⊕ ℕ) (M × V) (admStructure 𝕄.toDistinguished)
        (DepModel.tagAssignment s ∘ ρ₀) Φ :=
      (@GFFormula.realize_rename_iff L' V (V ⊕ ℕ) (M × V) _ (admStructure 𝕄.toDistinguished)
        inl hinl (DepModel.tagAssignment s ∘ ρ₀) Φ₀).mpr
        (by simpa [Function.comp_assoc, hρ₀] using hΦ₀_d)
    have hχ_d := @hΦχ (M × V) (admStructure 𝕄.toDistinguished) hNonempty
      (DepModel.tagAssignment s ∘ ρ₀) hΦ_d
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
    have hNotΨ : @GFFormula.Realize L' (V ⊕ ℕ) (M × V) (admStructure 𝕄.toDistinguished)
        (DepModel.tagAssignment s ∘ ρ₀) (.not ΨNeg) :=
      @hχΨ (M × V) (admStructure 𝕄.toDistinguished) hNonempty
        (DepModel.tagAssignment s ∘ ρ₀) hχ_d
    have hNotΨ₀ : ¬ @GFFormula.Realize L' V (M × V) (admStructure 𝕄.toDistinguished)
        (DepModel.tagAssignment s) ΨNeg₀ := by
      intro hΨ₀
      apply hNotΨ
      exact (@GFFormula.realize_rename_iff L' V (V ⊕ ℕ) (M × V) _
        (admStructure 𝕄.toDistinguished) inl hinl (DepModel.tagAssignment s ∘ ρ₀) ΨNeg₀).mpr
        (by simpa [Function.comp_assoc, hρ₀] using hΨ₀)
    have hψ_gf : @GFFormula.Realize L' V (M × V) (admStructure 𝕄.toDistinguished)
        (DepModel.tagAssignment s) ψ.toGFAdm := by
      by_contra hNotψ
      exact hNotΨ₀ ⟨DepModel.tagAssignment s, fun _ _ ↦ rfl,
        (realize_admGFGuard_admStructure 𝕄.toDistinguished _).mpr hs_d, hNotψ⟩
    exact (𝕄.realize_toDistinguished_iff s ψ).mp
      ((realize_toGFAdm_admStructure_iff 𝕄.toDistinguished hψ hs_d).mpr hψ_gf)

end HooglandMarxPillar

/-! ### 3. Unconditional Base Cases and Sharpness Witnesses (Standard Lean Axioms) -/

section BaseCasesAndSharpness

@[instance_reducible]
private def unitStructureAllTrue (L : Language.{u, v}) : L.Structure PUnit.{w + 1} where
  funMap _ _ := PUnit.unit
  RelMap _ _ := True

@[instance_reducible]
private def unitStructureExceptTrue {L : Language.{u, v}} {n : ℕ} (R₀ : L.Relations n) :
    L.Structure PUnit.{w + 1} where
  funMap _ _ := PUnit.unit
  RelMap {m} Q _ := (⟨m, Q⟩ : Σ k, L.Relations k) ≠ ⟨n, R₀⟩

/-- Unconditional weak Craig interpolation for $\mathrm{GF}$ formulas with disjoint relational
vocabularies under standard Lean axioms. -/
theorem GFFormula.exists_weakCraigInterpolant_of_disjoint_relVocab
    {L : Language.{u, v}} {Var : Type w} [DecidableEq Var]
    {φ ψ : GFFormula L Var} (hDisj : Disjoint φ.relVocab ψ.relVocab) (hImp : φ.Entails ψ) :
    ∃ χ : GFFormula L Var, (χ = .top ∨ χ = .bot) ∧ IsWeakCraigInterpolant φ ψ χ := by
  obtain ⟨χ, hTopBot, hCraig⟩ := exists_craig_interpolant_of_disjoint_relVocab hDisj hImp
  exact ⟨χ, hTopBot, hCraig.isWeakCraigInterpolant⟩

/-- Concrete positive Craig and weak-Craig interpolation witnesses under standard Lean axioms:
over a language with two unary relation symbols $R \neq S$, the disjoint-vocabulary unsatisfiable
pair $(R(0) \land \neg R(0)) \models_{\mathrm{GF}} S(0)$ admits a constant Boolean weak Craig
interpolant, and the shared-predicate implication $R(0) \models_{\mathrm{GF}} R(0) \lor S(0)$
admits the explicit Craig interpolant $R(0)$. -/
theorem GFFormula.exists_craig_interpolant_of_disjoint_witness :
    let L : Language.{0, 0} :=
      ⟨fun _ ↦ Empty, fun | 1 => Fin 2 | _ => Empty⟩
    let R : L.Relations 1 := (0 : Fin 2)
    let S : L.Relations 1 := (1 : Fin 2)
    let φDisj : GFFormula L ℕ :=
      GFFormula.and (GFFormula.rel R ![0]) (GFFormula.not (GFFormula.rel R ![0]))
    let ψDisj : GFFormula L ℕ := GFFormula.rel S ![0]
    let φShared : GFFormula L ℕ := GFFormula.rel R ![0]
    let ψShared : GFFormula L ℕ := (GFFormula.rel R ![0]).or (GFFormula.rel S ![0])
    (∃ χ : GFFormula L ℕ, (χ = .top ∨ χ = .bot) ∧ IsWeakCraigInterpolant φDisj ψDisj χ) ∧
      IsCraigInterpolant φShared ψShared φShared := by
  dsimp only
  let L : Language.{0, 0} :=
    ⟨fun _ ↦ Empty, fun | 1 => Fin 2 | _ => Empty⟩
  let R : L.Relations 1 := (0 : Fin 2)
  let S : L.Relations 1 := (1 : Fin 2)
  let φDisj : GFFormula L ℕ :=
    GFFormula.and (GFFormula.rel R ![0]) (GFFormula.not (GFFormula.rel R ![0]))
  let ψDisj : GFFormula L ℕ := GFFormula.rel S ![0]
  constructor
  · have hDisj : Disjoint φDisj.relVocab ψDisj.relVocab := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      simp only [φDisj, ψDisj, relVocab_and, relVocab_not, relVocab_rel, Set.union_self,
        Set.mem_singleton_iff] at hx1 hx2
      have hx := hx1.symm.trans hx2
      injection hx with _ hEq
      dsimp [R, S] at hEq
      exact Fin.zero_ne_one hEq
    have hImp : φDisj.Entails ψDisj := by
      intro M _ _ g ⟨h1, h2⟩
      exact False.elim (h2 h1)
    exact exists_weakCraigInterpolant_of_disjoint_relVocab hDisj hImp
  · refine ⟨wellGuarded_rel R ![0], fun _ _ _ _ h ↦ h, ?_, ?_, ?_⟩
    · intro M _ _ g h
      exact (realize_or g (GFFormula.rel R ![0]) (GFFormula.rel S ![0])).mpr (Or.inl h)
    · simp [freeVars_or, freeVars_rel]
    · simp [relVocab_or, relVocab_rel]

/-- Concrete negative sharpness witness under standard Lean axioms showing failure of interpolation
when shared predicates are removed: for $R \neq S$, neither the atomic validity
$R(0) \models_{\mathrm{GF}} R(0)$ admits a vocabulary-free interpolant nor the conjunction
$(R(0) \land S(0)) \models_{\mathrm{GF}} R(0)$ admits an interpolant omitting $R$. -/
theorem GFFormula.not_exists_interpolant_without_shared_rel_witness :
    let L : Language.{0, 0} :=
      ⟨fun _ ↦ Empty, fun | 1 => Fin 2 | _ => Empty⟩
    let R : L.Relations 1 := (0 : Fin 2)
    let S : L.Relations 1 := (1 : Fin 2)
    (¬ ∃ χ : GFFormula L ℕ,
      χ.relVocab = ∅ ∧ (GFFormula.rel R ![0]).Entails χ ∧ χ.Entails (GFFormula.rel R ![0])) ∧
    (¬ ∃ χ : GFFormula L ℕ,
      ⟨1, R⟩ ∉ χ.relVocab ∧
        ((GFFormula.rel R ![0]).and (GFFormula.rel S ![0])).Entails χ ∧
          χ.Entails (GFFormula.rel R ![0])) := by
  dsimp only
  let L : Language.{0, 0} :=
    ⟨fun _ ↦ Empty, fun | 1 => Fin 2 | _ => Empty⟩
  let R : L.Relations 1 := (0 : Fin 2)
  let S : L.Relations 1 := (1 : Fin 2)
  refine ⟨not_exists_interpolant_without_shared_rel R ![0], ?_⟩
  rintro ⟨χ, hNotMem, h1, h2⟩
  let g₀ : ℕ → PUnit.{1} := fun _ ↦ PUnit.unit
  have hPhi : @GFFormula.Realize L ℕ PUnit.{1} (unitStructureAllTrue L) g₀
      ((GFFormula.rel R ![0]).and (GFFormula.rel S ![0])) := ⟨trivial, trivial⟩
  have hChiAll : @GFFormula.Realize L ℕ PUnit.{1} (unitStructureAllTrue L) g₀ χ :=
    @h1 PUnit.{1} (unitStructureAllTrue L) ⟨PUnit.unit⟩ g₀ hPhi
  have hIff : @GFFormula.Realize L ℕ PUnit.{1} (unitStructureAllTrue L) g₀ χ ↔
      @GFFormula.Realize L ℕ PUnit.{1} (unitStructureExceptTrue R) g₀ χ :=
    @realize_comp_iff_of_surjective L ℕ PUnit.{1} PUnit.{1}
      (unitStructureAllTrue L) (unitStructureExceptTrue R) id Function.surjective_id χ
      (fun Q _ hQ ↦ by
        have hNe : (⟨_, Q⟩ : Σ k, L.Relations k) ≠ ⟨1, R⟩ := fun hEq ↦ hNotMem (hEq ▸ hQ)
        exact ⟨fun _ ↦ hNe, fun _ ↦ trivial⟩) g₀
  have hChiExc : @GFFormula.Realize L ℕ PUnit.{1} (unitStructureExceptTrue R) g₀ χ :=
    hIff.mp hChiAll
  exact @h2 PUnit.{1} (unitStructureExceptTrue R) ⟨PUnit.unit⟩ g₀ hChiExc rfl

end BaseCasesAndSharpness

end FirstOrder.Language
