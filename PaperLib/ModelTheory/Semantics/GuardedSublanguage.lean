module

public import PaperLib.ModelTheory.GuardedFragment.Interpolation
public import PaperLib.ModelTheory.GuardedFragment.ScottNormalForm
public import Mathlib.ModelTheory.Satisfiability

/-!
# Sublanguage Reductions and First-Order Translation for the Guarded Fragment

This module develops sublanguage morphisms, finite relational vocabulary reductions, standard
first-order translations, and the compactness dichotomy between guarded interpolants and
elementary-agreement pairs of models for the equality-free Guarded Fragment ($\mathrm{GF}$).
All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.ModelTheory.GuardedFragment.gfRelReductStructure`: relational reduct of a
  nonempty $L_2$-structure along an arity-preserving map of relation symbols.
- `PaperLib.ModelTheory.GuardedFragment.gfGuardRename`,
  `PaperLib.ModelTheory.GuardedFragment.gfFormulaRename`: renaming of variables inside
  $\mathrm{GF}$ guards and formulas.
- `PaperLib.ModelTheory.GuardedFragment.RelListLang`,
  `PaperLib.ModelTheory.GuardedFragment.relListInclusion`,
  `PaperLib.ModelTheory.GuardedFragment.gfFormulaRelList`,
  `PaperLib.ModelTheory.GuardedFragment.restrictGFFormula`,
  `PaperLib.ModelTheory.GuardedFragment.expandRelListStructure`: the finite relational language
  induced by a list of relation symbols, its canonical inclusion into the ambient language,
  syntactic restriction of formulas, and structure expansion.
- `PaperLib.ModelTheory.GuardedFragment.gfToFormula`,
  `PaperLib.ModelTheory.GuardedFragment.gfToSentenceWithConsts`,
  `PaperLib.ModelTheory.GuardedFragment.gfClosedToSentence`: compositional embedding of
  $\mathrm{GF}$ into standard first-order formulas and constant-expanded sentences.

## Main results

- `PaperLib.ModelTheory.GuardedFragment.isSelfGuarded_mapRel_iff`,
  `PaperLib.ModelTheory.GuardedFragment.relVocab_mapRel`,
  `PaperLib.ModelTheory.GuardedFragment.guardVocab_mapRel`,
  `PaperLib.ModelTheory.GuardedFragment.realize_mapRel_gfRelReductStructure_iff`,
  `PaperLib.ModelTheory.GuardedFragment.realize_gfFormulaRename_iff`: vocabulary and semantic
  invariance under relational symbol maps (`FirstOrder.Language.GFFormula.mapRel`) and
  injective variable renamings.
- `PaperLib.ModelTheory.GuardedFragment.countable_symbols_relListLang`,
  `PaperLib.ModelTheory.GuardedFragment.relListInclusion_injective`,
  `PaperLib.ModelTheory.GuardedFragment.mapRel_relListInclusion_restrictGFFormula`,
  `PaperLib.ModelTheory.GuardedFragment.realize_expandRelListStructure_iff`: countability of
  finite-list sublanguages and exact round-trip syntactic and semantic correspondence.
- `PaperLib.ModelTheory.GuardedFragment.realize_gfToFormula`,
  `PaperLib.ModelTheory.GuardedFragment.realize_gfToSentenceWithConsts_iff`,
  `PaperLib.ModelTheory.GuardedFragment.realize_gfClosedToSentence_iff`: semantic equivalence of
  the first-order translation and its constant-expanded sentence forms.
- `PaperLib.ModelTheory.GuardedFragment.exists_weak_interpolant_or_agreeing_models`: compactness
  dichotomy asserting that either a closed well-guarded $\Sigma_0$-formula separates $\varphi_0$
  and $\psi_0$, or there exist two models realizing $\varphi_0$ and $\psi_0$ that agree on all
  closed well-guarded $\Sigma_0$-formulas.

## References

- H. Andréka, I. Németi, and J. van Benthem, *Modal languages and bounded fragments of predicate
  logic*, Journal of Philosophical Logic 27 (1998), 217–274.
- E. Hoogland and M. Marx, *Interpolation and definability in guarded fragments*, Studia Logica
  70 (2002), 373–409.
- J. van Benthem, B. ten Cate, and R. Koudijs, *Local Dependence and Guarding*, arXiv:2206.06046
  (2022).
-/

public section

namespace PaperLib.ModelTheory.GuardedFragment

open FirstOrder FirstOrder.Language

universe u u₁ u₂ v v₁ v₂ w w' z

/-! ### Relational Symbol Maps, Reducts, and Variable Renamings -/

section RelMap

variable {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}} {Var : Type w} {M : Type z}

@[simp]
theorem isSelfGuarded_mapRel_iff
    (f : ∀ {n : ℕ}, L₁.Relations n → L₂.Relations n) (φ : GFFormula L₁ Var) :
    (φ.mapRel f).IsSelfGuarded ↔ φ.IsSelfGuarded := by
  cases φ <;> simp

/-- The relational vocabulary of `φ.mapRel f` is the image of `φ.relVocab` under `f`. -/
theorem relVocab_mapRel
    (f : ∀ {n : ℕ}, L₁.Relations n → L₂.Relations n) (φ : GFFormula L₁ Var) :
    (φ.mapRel f).relVocab =
      (fun p : Σ n, L₁.Relations n ↦ ⟨p.1, f p.2⟩) '' φ.relVocab := by
  induction φ with
  | top => simp [GFFormula.mapRel_top]
  | rel R ts => simp [GFFormula.mapRel_rel]
  | not φ ih => simp only [GFFormula.mapRel_not, GFFormula.relVocab_not, ih]
  | and φ ψ ihφ ihψ =>
    simp only [GFFormula.mapRel_and, GFFormula.relVocab_and, Set.image_union, ihφ, ihψ]
  | existsGuarded Y G φ ih =>
    cases G
    simp only [GFFormula.mapRel_existsGuarded, GFFormula.relVocab_existsGuarded,
      Set.image_union, Set.image_singleton, ih]

/-- The guard vocabulary of `φ.mapRel f` is the image of `φ.guardVocab` under `f`. -/
theorem guardVocab_mapRel
    (f : ∀ {n : ℕ}, L₁.Relations n → L₂.Relations n) (φ : GFFormula L₁ Var) :
    (φ.mapRel f).guardVocab =
      (fun p : Σ n, L₁.Relations n ↦ ⟨p.1, f p.2⟩) '' φ.guardVocab := by
  induction φ with
  | top | rel _ _ => simp
  | not φ ih => simp only [GFFormula.mapRel_not, GFFormula.guardVocab_not, ih]
  | and φ ψ ihφ ihψ =>
    simp only [GFFormula.mapRel_and, GFFormula.guardVocab_and, Set.image_union, ihφ, ihψ]
  | existsGuarded Y G φ ih =>
    cases G
    simp only [GFFormula.mapRel_existsGuarded, GFFormula.guardVocab_existsGuarded,
      Set.image_union, Set.image_singleton, ih]

/-- Relational reduct of an $L_2$-structure $M$ along an arity-preserving map of relation symbols
$f : \forall n, L_1.\mathrm{Relations}\,n \to L_2.\mathrm{Relations}\,n$, assigning arbitrary
values to function symbols since $\mathrm{GF}$ formulas contain no function symbols. -/
@[instance_reducible]
noncomputable def gfRelReductStructure (f : ∀ {n : ℕ}, L₁.Relations n → L₂.Relations n)
    {M : Type z} [L₂.Structure M] [Nonempty M] : L₁.Structure M where
  funMap _ _ := Classical.arbitrary M
  RelMap R d := Structure.RelMap (f R) d

@[simp]
theorem gfRelReductStructure_relMap
    (f : ∀ {n : ℕ}, L₁.Relations n → L₂.Relations n)
    [L₂.Structure M] [Nonempty M] {n : ℕ} (R : L₁.Relations n) (d : Fin n → M) :
    @Structure.RelMap L₁ M (gfRelReductStructure f) n R d ↔ Structure.RelMap (f R) d := by
  rfl

/-- Satisfaction of a $\mathrm{GF}$ formula $\varphi$ in the relational reduct
`gfRelReductStructure` agrees with satisfaction of `φ.mapRel f` in the target $L_2$-structure. -/
theorem realize_mapRel_gfRelReductStructure_iff
    (f : ∀ {n : ℕ}, L₁.Relations n → L₂.Relations n)
    [L₂.Structure M] [Nonempty M] (g : Var → M) (φ : GFFormula L₁ Var) :
    @GFFormula.Realize L₁ Var M (gfRelReductStructure f) g φ ↔
      (φ.mapRel f).Realize g :=
  (@GFFormula.realize_mapRel L₁ L₂ Var M (gfRelReductStructure f) inferInstance f
    (fun _ _ ↦ Iff.rfl) g φ).symm

end RelMap

section Rename

variable {L : Language.{u, v}} {Var : Type w} {Var' : Type w'} {M : Type z}

/-- Rename the variables of an atomic $\mathrm{GF}$ guard along $\rho : \mathrm{Var} \to
\mathrm{Var}'$. -/
@[expose, simps]
def gfGuardRename (ρ : Var → Var') (G : GFGuard L Var) : GFGuard L Var' where
  n := G.n
  R := G.R
  ts := ρ ∘ G.ts

@[simp]
theorem gfGuardRename_mk (ρ : Var → Var') {n : ℕ} (R : L.Relations n) (ts : Fin n → Var) :
    gfGuardRename ρ (GFGuard.mk n R ts) = GFGuard.mk n R (ρ ∘ ts) := rfl

@[simp]
theorem gfGuardRename_vars [DecidableEq Var] [DecidableEq Var']
    (ρ : Var → Var') (G : GFGuard L Var) :
    (gfGuardRename ρ G).vars = G.vars.image ρ := by
  cases G
  ext x
  simp only [gfGuardRename_mk, GFGuard.mem_vars, Finset.mem_image, Function.comp_apply]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨_, ⟨i, rfl⟩, hi⟩, fun ⟨_, ⟨i, hi₁⟩, hi₂⟩ ↦ ⟨i, hi₁ ▸ hi₂⟩⟩

/-- Rename all variables (free and bound) in a $\mathrm{GF}$ formula along
$\rho : \mathrm{Var} \to \mathrm{Var}'$. -/
def gfFormulaRename [DecidableEq Var'] (ρ : Var → Var') :
    GFFormula L Var → GFFormula L Var'
  | .top => .top
  | .rel R ts => .rel R (ρ ∘ ts)
  | .not φ => .not (gfFormulaRename ρ φ)
  | .and φ ψ => .and (gfFormulaRename ρ φ) (gfFormulaRename ρ ψ)
  | .existsGuarded Y G φ =>
      .existsGuarded (Y.image ρ) (gfGuardRename ρ G) (gfFormulaRename ρ φ)

@[simp]
theorem gfFormulaRename_top [DecidableEq Var'] (ρ : Var → Var') :
    gfFormulaRename ρ (.top : GFFormula L Var) = .top := by rfl

@[simp]
theorem gfFormulaRename_rel [DecidableEq Var'] (ρ : Var → Var')
    {n : ℕ} (R : L.Relations n) (ts : Fin n → Var) :
    gfFormulaRename ρ (.rel R ts : GFFormula L Var) = .rel R (ρ ∘ ts) := by rfl

@[simp]
theorem gfFormulaRename_not [DecidableEq Var'] (ρ : Var → Var') (φ : GFFormula L Var) :
    gfFormulaRename ρ (.not φ) = .not (gfFormulaRename ρ φ) := by rfl

@[simp]
theorem gfFormulaRename_and [DecidableEq Var'] (ρ : Var → Var') (φ ψ : GFFormula L Var) :
    gfFormulaRename ρ (.and φ ψ) = .and (gfFormulaRename ρ φ) (gfFormulaRename ρ ψ) := by rfl

@[simp]
theorem gfFormulaRename_existsGuarded [DecidableEq Var'] (ρ : Var → Var')
    (Y : Finset Var) (G : GFGuard L Var) (φ : GFFormula L Var) :
    gfFormulaRename ρ (.existsGuarded Y G φ) =
      .existsGuarded (Y.image ρ) (gfGuardRename ρ G) (gfFormulaRename ρ φ) := by rfl

/-- The free variables of `gfFormulaRename ρ φ` are contained in the image of `φ.freeVars`
under `ρ`. -/
theorem gfFormulaRename_freeVars [DecidableEq Var] [DecidableEq Var']
    (ρ : Var → Var') (φ : GFFormula L Var) :
    (gfFormulaRename ρ φ).freeVars ⊆ φ.freeVars.image ρ := by
  induction φ with
  | top => simp
  | rel R ts =>
    simp only [gfFormulaRename_rel, GFFormula.freeVars_rel, Finset.image_image,
      Finset.Subset.refl]
  | not φ ih => exact ih
  | and φ ψ ihφ ihψ =>
    simp only [gfFormulaRename_and, GFFormula.freeVars_and, Finset.image_union]
    exact Finset.union_subset_union ihφ ihψ
  | existsGuarded Y G φ ih =>
    intro z hz
    simp only [gfFormulaRename_existsGuarded, GFFormula.freeVars_existsGuarded,
      gfGuardRename_vars, Finset.mem_sdiff, Finset.mem_union] at hz
    rcases hz with ⟨hzU, hzY⟩
    have hzIm : z ∈ (G.vars ∪ φ.freeVars).image ρ := by
      rw [Finset.image_union]
      exact hzU.elim (fun h ↦ Finset.mem_union_left _ h) fun h ↦ Finset.mem_union_right _ (ih h)
    rcases Finset.mem_image.mp hzIm with ⟨x, hx, rfl⟩
    refine Finset.mem_image.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hx, fun hxY ↦ ?_⟩, rfl⟩
    exact hzY (Finset.mem_image_of_mem ρ hxY)

/-- Under an injective variable renaming `ρ`, `(gfFormulaRename ρ φ).freeVars` equals
`φ.freeVars.image ρ`. -/
theorem gfFormulaRename_freeVars_of_injective [DecidableEq Var] [DecidableEq Var']
    {ρ : Var → Var'} (hρ : Function.Injective ρ) (φ : GFFormula L Var) :
    (gfFormulaRename ρ φ).freeVars = φ.freeVars.image ρ := by
  induction φ with
  | top => simp
  | rel R ts => simp [Finset.image_image]
  | not φ ih => exact ih
  | and φ ψ ihφ ihψ =>
    simp only [gfFormulaRename_and, GFFormula.freeVars_and, Finset.image_union, ihφ, ihψ]
  | existsGuarded Y G φ ih =>
    simp only [gfFormulaRename_existsGuarded, GFFormula.freeVars_existsGuarded,
      gfGuardRename_vars, ih, ← Finset.image_union, Finset.image_sdiff _ _ hρ]

/-- Variable renaming preserves well-guardedness of $\mathrm{GF}$ formulas. -/
theorem gfFormulaRename_wellGuarded [DecidableEq Var] [DecidableEq Var']
    (ρ : Var → Var') {φ : GFFormula L Var} (hφ : φ.WellGuarded) :
    (gfFormulaRename ρ φ).WellGuarded := by
  induction φ with
  | top | rel _ _ => trivial
  | not φ ih => exact ih hφ
  | and φ ψ ihφ ihψ => exact ⟨ihφ hφ.1, ihψ hφ.2⟩
  | existsGuarded Y G φ ih =>
    rcases hφ with ⟨hφ_sub, hY_sub, hφ_wg⟩
    refine ⟨?_, ?_, ih hφ_wg⟩
    · calc
        (gfFormulaRename ρ φ).freeVars ⊆ φ.freeVars.image ρ :=
          gfFormulaRename_freeVars ρ φ
        _ ⊆ G.vars.image ρ := Finset.image_subset_image hφ_sub
        _ = (gfGuardRename ρ G).vars := (gfGuardRename_vars ρ G).symm
    · rw [gfGuardRename_vars]
      exact Finset.image_subset_image hY_sub

@[simp]
theorem gfFormulaRename_isSelfGuarded [DecidableEq Var']
    (ρ : Var → Var') (φ : GFFormula L Var) :
    (gfFormulaRename ρ φ).IsSelfGuarded ↔ φ.IsSelfGuarded := by
  cases φ <;> rfl

@[simp]
theorem gfFormulaRename_relVocab [DecidableEq Var']
    (ρ : Var → Var') (φ : GFFormula L Var) :
    (gfFormulaRename ρ φ).relVocab = φ.relVocab := by
  induction φ with
  | top | rel _ _ => rfl
  | not φ ih => exact ih
  | and φ ψ ihφ ihψ =>
    simp only [gfFormulaRename_and, GFFormula.relVocab_and, ihφ, ihψ]
  | existsGuarded Y G φ ih =>
    cases G
    simp only [gfFormulaRename_existsGuarded, gfGuardRename_mk, GFFormula.relVocab_existsGuarded,
      ih]

@[simp]
theorem gfFormulaRename_guardVocab [DecidableEq Var']
    (ρ : Var → Var') (φ : GFFormula L Var) :
    (gfFormulaRename ρ φ).guardVocab = φ.guardVocab := by
  induction φ with
  | top | rel _ _ => rfl
  | not φ ih => exact ih
  | and φ ψ ihφ ihψ =>
    simp only [gfFormulaRename_and, GFFormula.guardVocab_and, ihφ, ihψ]
  | existsGuarded Y G φ ih =>
    cases G
    simp only [gfFormulaRename_existsGuarded, gfGuardRename_mk,
      GFFormula.guardVocab_existsGuarded, ih]

/-- Semantic invariance of $\mathrm{GF}$ formulas under injective variable renaming. -/
theorem realize_gfFormulaRename_iff [DecidableEq Var'] [L.Structure M]
    {ρ : Var → Var'} (hρ : Function.Injective ρ) (g : Var' → M) (φ : GFFormula L Var) :
    (gfFormulaRename ρ φ).Realize g ↔ φ.Realize (g ∘ ρ) := by
  classical
  induction φ generalizing g with
  | top => rfl
  | rel R ts => rfl
  | not φ ih => exact not_congr (ih g)
  | and φ ψ ihφ ihψ => exact and_congr (ihφ g) (ihψ g)
  | existsGuarded Y G φ ih =>
    simp only [gfFormulaRename_existsGuarded, GFFormula.realize_existsGuarded]
    constructor
    · rintro ⟨g', hg', hG, hφ⟩
      refine ⟨g' ∘ ρ, fun z hz ↦ ?_, hG, (ih g').mp hφ⟩
      apply hg'
      intro hzIm
      rcases Finset.mem_image.mp hzIm with ⟨y, hy, hyEq⟩
      exact hz (hρ hyEq ▸ hy)
    · rintro ⟨h, hh, hG, hφ⟩
      let g' : Var' → M := fun z' ↦
        if hz' : ∃ z : Var, ρ z = z' then h (Classical.choose hz') else g z'
      have hComp : g' ∘ ρ = h := funext fun z ↦ by
        dsimp only [Function.comp_apply, g']
        split_ifs with hex
        · rw [hρ (Classical.choose_spec hex)]
        · exact False.elim (hex ⟨z, rfl⟩)
      refine ⟨g', fun z' hz' ↦ ?_, ?_, (ih g').mpr ?_⟩
      · dsimp only [g']
        split_ifs with hex
        · have hzY : Classical.choose hex ∉ Y := fun hmem ↦
            hz' (Finset.mem_image.mpr ⟨Classical.choose hex, hmem, Classical.choose_spec hex⟩)
          calc
            h (Classical.choose hex) = (g ∘ ρ) (Classical.choose hex) := hh _ hzY
            _ = g z' := congrArg g (Classical.choose_spec hex)
        · rfl
      · cases G
        simpa only [gfGuardRename_mk, GFGuard.realize_mk, ← Function.comp_assoc, hComp] using hG
      · rwa [hComp]

end Rename

/-! ### Finite Relational List Language `RelListLang` -/

section RelList

variable {L : Language.{u, v}} {Var : Type w} {M : Type z}

/-- The purely relational language generated by a finite list `l` of relation symbols with arity,
living in universe `0` regardless of the universe levels of the ambient language `L`. -/
@[expose]
def RelListLang (l : List (Σ n, L.Relations n)) : Language.{0, 0} where
  Functions _ := Empty
  Relations n := { i : Fin l.length // (l[i]).1 = n }

/-- The symbol type of a finite relational list language `RelListLang l` is countable. -/
theorem countable_symbols_relListLang (l : List (Σ n, L.Relations n)) :
    Countable (RelListLang l).Symbols := by
  have hFun : Countable (Σ n, (RelListLang l).Functions n) := by
    have : IsEmpty (Σ n, (RelListLang l).Functions n) := ⟨fun p ↦ p.2.elim⟩
    infer_instance
  have hRel : Countable (Σ n, (RelListLang l).Relations n) := by
    refine Function.Injective.countable (f := fun p : Σ n, (RelListLang l).Relations n ↦ p.2.1) ?_
    intro p₁ p₂ hEq
    rcases p₁ with ⟨n₁, ⟨i₁, hi₁⟩⟩
    rcases p₂ with ⟨n₂, ⟨i₂, hi₂⟩⟩
    dsimp only at hEq
    subst hEq
    have hn : n₁ = n₂ := hi₁.symm.trans hi₂
    subst hn
    rfl
  exact instCountableSum

/-- Canonical arity-preserving inclusion of relation symbols from `RelListLang l` into `L`. -/
@[expose]
def relListInclusion (l : List (Σ n, L.Relations n)) {n : ℕ}
    (r : (RelListLang l).Relations n) : L.Relations n :=
  r.2 ▸ (l[r.1]).2

private theorem sigma_relListInclusion_eq (l : List (Σ n, L.Relations n))
    {n : ℕ} (r : (RelListLang l).Relations n) :
    (⟨n, relListInclusion l r⟩ : Σ k, L.Relations k) = l[r.1] := by
  rcases r with ⟨i, hi⟩
  dsimp only [relListInclusion]
  cases hi
  rfl

/-- When the symbol list `l` is duplicate-free, `relListInclusion l` is injective on bundled
relation symbols `Σ n, (RelListLang l).Relations n`. -/
theorem relListInclusion_injective {l : List (Σ n, L.Relations n)} (hl : l.Nodup) :
    Function.Injective (fun p : Σ n, (RelListLang l).Relations n ↦
      (⟨p.1, relListInclusion l p.2⟩ : Σ n, L.Relations n)) := by
  intro p₁ p₂ hEq
  rcases p₁ with ⟨n₁, r₁⟩
  rcases p₂ with ⟨n₂, r₂⟩
  dsimp only at hEq
  rw [sigma_relListInclusion_eq l r₁, sigma_relListInclusion_eq l r₂] at hEq
  have hi : r₁.1 = r₂.1 := Fin.ext ((List.Nodup.getElem_inj_iff hl).mp hEq)
  have hn : n₁ = n₂ := r₁.2.symm.trans ((congrArg (fun i ↦ (l[i]).1) hi).trans r₂.2)
  subst hn
  exact congrArg (Sigma.mk n₁) (Subtype.ext hi)

/-- Collect all relation symbols (with arity) occurring in a $\mathrm{GF}$ formula into a list. -/
def gfFormulaRelList : GFFormula L Var → List (Σ n, L.Relations n)
  | .top => []
  | .rel R _ => [⟨_, R⟩]
  | .not φ => gfFormulaRelList φ
  | .and φ ψ => gfFormulaRelList φ ++ gfFormulaRelList ψ
  | .existsGuarded _ G φ => ⟨G.n, G.R⟩ :: gfFormulaRelList φ

@[simp]
theorem gfFormulaRelList_top :
    gfFormulaRelList (.top : GFFormula L Var) = [] := by rfl

@[simp]
theorem gfFormulaRelList_rel {n : ℕ} (R : L.Relations n) (ts : Fin n → Var) :
    gfFormulaRelList (.rel R ts : GFFormula L Var) = [⟨n, R⟩] := by rfl

@[simp]
theorem gfFormulaRelList_not (φ : GFFormula L Var) :
    gfFormulaRelList (.not φ) = gfFormulaRelList φ := by rfl

@[simp]
theorem gfFormulaRelList_and (φ ψ : GFFormula L Var) :
    gfFormulaRelList (.and φ ψ) = gfFormulaRelList φ ++ gfFormulaRelList ψ := by rfl

@[simp]
theorem gfFormulaRelList_existsGuarded (Y : Finset Var) (G : GFGuard L Var)
    (φ : GFFormula L Var) :
    gfFormulaRelList (.existsGuarded Y G φ) = ⟨G.n, G.R⟩ :: gfFormulaRelList φ := by rfl

@[simp]
theorem mem_gfFormulaRelList_iff (φ : GFFormula L Var) (x : Σ n, L.Relations n) :
    x ∈ gfFormulaRelList φ ↔ x ∈ φ.relVocab := by
  induction φ with
  | top => simp
  | rel R ts => simp
  | not φ ih => exact ih
  | and φ ψ ihφ ihψ =>
    simp only [gfFormulaRelList_and, List.mem_append, GFFormula.relVocab_and, Set.mem_union,
      ihφ, ihψ]
  | existsGuarded Y G φ ih =>
    simp only [gfFormulaRelList_existsGuarded, List.mem_cons, GFFormula.relVocab_existsGuarded,
      Set.mem_union, Set.mem_singleton_iff, ih]

private noncomputable def relOfMemList (l : List (Σ n, L.Relations n)) {n : ℕ}
    (R : L.Relations n) (h : (⟨n, R⟩ : Σ k, L.Relations k) ∈ l) :
    (RelListLang l).Relations n :=
  have hex : ∃ i : Fin l.length, l[i] = ⟨n, R⟩ := by
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp h
    exact ⟨⟨i, hi⟩, heq⟩
  let i := Classical.choose hex
  ⟨i, congrArg Sigma.fst (Classical.choose_spec hex)⟩

private theorem relListInclusion_relOfMemList (l : List (Σ n, L.Relations n)) {n : ℕ}
    (R : L.Relations n) (h : (⟨n, R⟩ : Σ k, L.Relations k) ∈ l) :
    relListInclusion l (relOfMemList l R h) = R := by
  have hex : ∃ i : Fin l.length, l[i] = ⟨n, R⟩ := by
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp h
    exact ⟨⟨i, hi⟩, heq⟩
  have hspec : l[Classical.choose hex] = ⟨n, R⟩ := Classical.choose_spec hex
  have hsig : (⟨n, relListInclusion l (relOfMemList l R h)⟩ : Σ k, L.Relations k) = ⟨n, R⟩ :=
    (sigma_relListInclusion_eq l _).trans hspec
  exact eq_of_heq (Sigma.ext_iff.mp hsig).2

/-- Restrict a $\mathrm{GF}$ formula over `L` whose relational vocabulary lies in `l` to an
equivalent $\mathrm{GF}$ formula over the finite-list language `RelListLang l`. -/
noncomputable def restrictGFFormula (l : List (Σ n, L.Relations n)) :
    ∀ (φ : GFFormula L Var), (∀ x ∈ φ.relVocab, x ∈ l) → GFFormula (RelListLang l) Var
  | .top, _ => .top
  | .rel R ts, h =>
      .rel (relOfMemList l R (h ⟨_, R⟩ (Set.mem_singleton _))) ts
  | .not φ, h => .not (restrictGFFormula l φ h)
  | .and φ ψ, h =>
      .and (restrictGFFormula l φ fun x hx ↦ h x (Set.mem_union_left _ hx))
        (restrictGFFormula l ψ fun x hx ↦ h x (Set.mem_union_right _ hx))
  | .existsGuarded Y G φ, h =>
      let rG := relOfMemList l G.R (h ⟨G.n, G.R⟩ (Set.mem_union_left _ (Set.mem_singleton _)))
      .existsGuarded Y ⟨G.n, rG, G.ts⟩
        (restrictGFFormula l φ fun x hx ↦ h x (Set.mem_union_right _ hx))

@[simp]
theorem mapRel_relListInclusion_restrictGFFormula
    (l : List (Σ n, L.Relations n)) (φ : GFFormula L Var) (h : ∀ x ∈ φ.relVocab, x ∈ l) :
    (restrictGFFormula l φ h).mapRel (relListInclusion l) = φ := by
  induction φ with
  | top => simp only [restrictGFFormula, GFFormula.mapRel_top]
  | rel R ts =>
    simp only [restrictGFFormula, GFFormula.mapRel_rel, relListInclusion_relOfMemList]
  | not φ ih =>
    simp only [restrictGFFormula, GFFormula.mapRel_not, ih h]
  | and φ ψ ihφ ihψ =>
    simp only [restrictGFFormula, GFFormula.mapRel_and,
      ihφ (fun x hx ↦ h x (Set.mem_union_left _ hx)),
      ihψ (fun x hx ↦ h x (Set.mem_union_right _ hx))]
  | existsGuarded Y G φ ih =>
    simp only [restrictGFFormula, GFFormula.mapRel_existsGuarded,
      ih (fun x hx ↦ h x (Set.mem_union_right _ hx))]
    congr 1
    cases G
    simp only [relListInclusion_relOfMemList]

@[simp]
theorem freeVars_restrictGFFormula [DecidableEq Var]
    (l : List (Σ n, L.Relations n)) (φ : GFFormula L Var) (h : ∀ x ∈ φ.relVocab, x ∈ l) :
    (restrictGFFormula l φ h).freeVars = φ.freeVars := by
  rw [← GFFormula.freeVars_mapRel (relListInclusion l),
    mapRel_relListInclusion_restrictGFFormula]

@[simp]
theorem wellGuarded_restrictGFFormula [DecidableEq Var]
    (l : List (Σ n, L.Relations n)) (φ : GFFormula L Var) (h : ∀ x ∈ φ.relVocab, x ∈ l) :
    (restrictGFFormula l φ h).WellGuarded ↔ φ.WellGuarded := by
  rw [← GFFormula.wellGuarded_mapRel (relListInclusion l),
    mapRel_relListInclusion_restrictGFFormula]

@[simp]
theorem isSelfGuarded_restrictGFFormula
    (l : List (Σ n, L.Relations n)) (φ : GFFormula L Var) (h : ∀ x ∈ φ.relVocab, x ∈ l) :
    (restrictGFFormula l φ h).IsSelfGuarded ↔ φ.IsSelfGuarded := by
  rw [← isSelfGuarded_mapRel_iff (relListInclusion l),
    mapRel_relListInclusion_restrictGFFormula]

/-- Image of `(restrictGFFormula l φ h).relVocab` under `relListInclusion l` equals
`φ.relVocab`. -/
theorem relVocab_restrictGFFormula
    (l : List (Σ n, L.Relations n)) (φ : GFFormula L Var) (h : ∀ x ∈ φ.relVocab, x ∈ l) :
    (fun p : Σ n, (RelListLang l).Relations n ↦
        (⟨p.1, relListInclusion l p.2⟩ : Σ n, L.Relations n)) ''
      (restrictGFFormula l φ h).relVocab = φ.relVocab := by
  rw [← relVocab_mapRel (relListInclusion l),
    mapRel_relListInclusion_restrictGFFormula]

/-- Image of `(restrictGFFormula l φ h).guardVocab` under `relListInclusion l` equals
`φ.guardVocab`. -/
theorem guardVocab_restrictGFFormula
    (l : List (Σ n, L.Relations n)) (φ : GFFormula L Var) (h : ∀ x ∈ φ.relVocab, x ∈ l) :
    (fun p : Σ n, (RelListLang l).Relations n ↦
        (⟨p.1, relListInclusion l p.2⟩ : Σ n, L.Relations n)) ''
      (restrictGFFormula l φ h).guardVocab = φ.guardVocab := by
  rw [← guardVocab_mapRel (relListInclusion l),
    mapRel_relListInclusion_restrictGFFormula]

/-- Expand a `(RelListLang l)`-structure on a nonempty type `M` to an `L`-structure by
interpreting each relation symbol `R` via any matching symbol in `RelListLang l`. -/
@[instance_reducible]
noncomputable def expandRelListStructure (l : List (Σ n, L.Relations n))
    {M : Type z} [(RelListLang l).Structure M] [Nonempty M] : L.Structure M where
  funMap _ _ := Classical.arbitrary M
  RelMap R d := ∃ r : (RelListLang l).Relations _, relListInclusion l r = R ∧ Structure.RelMap r d

theorem expandRelListStructure_relMap (l : List (Σ n, L.Relations n))
    [(RelListLang l).Structure M] [Nonempty M] {n : ℕ} (R : L.Relations n) (d : Fin n → M) :
    @Structure.RelMap L M (expandRelListStructure l) n R d ↔
      ∃ r : (RelListLang l).Relations n, relListInclusion l r = R ∧ Structure.RelMap r d := by
  rfl

/-- On duplicate-free symbol lists `l`, interpreting `ψ.mapRel (relListInclusion l)` in
the expanded structure `expandRelListStructure l` agrees with interpreting `ψ` directly. -/
theorem realize_expandRelListStructure_iff
    {l : List (Σ n, L.Relations n)} (hl : l.Nodup)
    [(RelListLang l).Structure M] [Nonempty M]
    (g : Var → M) (ψ : GFFormula (RelListLang l) Var) :
    @GFFormula.Realize L Var M (expandRelListStructure l) g
        (ψ.mapRel (relListInclusion l)) ↔
      ψ.Realize g := by
  refine GFFormula.realize_mapRel (expandRelListStructure l) (relListInclusion l)
    (fun {n} r d ↦ ?_) g ψ
  rw [expandRelListStructure_relMap]
  constructor
  · rintro ⟨r', hr', hRel⟩
    have hEq : (⟨_, relListInclusion l r'⟩ : Σ n, L.Relations n) =
        ⟨_, relListInclusion l r⟩ := congrArg (Sigma.mk _) hr'
    have hp := relListInclusion_injective hl (a₁ := ⟨_, r'⟩) (a₂ := ⟨_, r⟩) hEq
    obtain rfl : r' = r := eq_of_heq (Sigma.ext_iff.mp hp).2
    exact hRel
  · exact fun hRel ↦ ⟨r, rfl, hRel⟩

end RelList

/-! ### First-Order Translation and Compactness Double-Model Dichotomy -/

section FOTranslation

variable {L : Language.{u, v}} {Var : Type w} {M : Type z}

/-- Standard first-order translation of a $\mathrm{GF}$ formula $\varphi$ into `L.Formula Var`. -/
noncomputable def gfToFormula [DecidableEq Var] : GFFormula L Var → L.Formula Var
  | .top => ⊤
  | .rel R ts => R.formula (fun i ↦ Term.var (ts i))
  | .not φ => (gfToFormula φ).not
  | .and φ ψ => gfToFormula φ ⊓ gfToFormula ψ
  | .existsGuarded Y G φ =>
      let ρ : Var → Var ⊕ Fin Y.card :=
        fun z ↦ if hz : z ∈ Y then
          Sum.inr (Fin.cast (Fintype.card_coe Y) (Fintype.equivFin ↥Y ⟨z, hz⟩))
        else Sum.inl z
      let gAtom : L.Formula Var := G.R.formula (fun i ↦ Term.var (G.ts i))
      BoundedFormula.exs (BoundedFormula.relabel ρ (gAtom ⊓ gfToFormula φ))

@[simp]
theorem gfToFormula_top [DecidableEq Var] :
    gfToFormula (.top : GFFormula L Var) = ⊤ := by rfl

@[simp]
theorem gfToFormula_rel [DecidableEq Var] {n : ℕ} (R : L.Relations n) (ts : Fin n → Var) :
    gfToFormula (.rel R ts : GFFormula L Var) = R.formula (fun i ↦ Term.var (ts i)) := by rfl

@[simp]
theorem gfToFormula_not [DecidableEq Var] (φ : GFFormula L Var) :
    gfToFormula (.not φ) = (gfToFormula φ).not := by rfl

@[simp]
theorem gfToFormula_and [DecidableEq Var] (φ ψ : GFFormula L Var) :
    gfToFormula (.and φ ψ) = gfToFormula φ ⊓ gfToFormula ψ := by rfl

/-- Equation lemma expanding `gfToFormula` on a guarded existential quantifier. -/
theorem gfToFormula_existsGuarded [DecidableEq Var]
    (Y : Finset Var) (G : GFGuard L Var) (φ : GFFormula L Var) :
    gfToFormula (.existsGuarded Y G φ) =
      BoundedFormula.exs
        (BoundedFormula.relabel
          (fun z ↦ if hz : z ∈ Y then
            Sum.inr (Fin.cast (Fintype.card_coe Y) (Fintype.equivFin ↥Y ⟨z, hz⟩))
          else Sum.inl z)
          ((G.R.formula (fun i ↦ Term.var (G.ts i))) ⊓ gfToFormula φ)) := by
  rfl

/-- Semantic equivalence between a $\mathrm{GF}$ formula $\varphi$ and its standard first-order
translation `gfToFormula φ`. -/
@[simp]
theorem realize_gfToFormula [DecidableEq Var] [L.Structure M]
    (g : Var → M) (φ : GFFormula L Var) :
    (gfToFormula φ).Realize g ↔ φ.Realize g := by
  induction φ generalizing g with
  | top => simp
  | rel R ts => rfl
  | not φ ih =>
    rw [gfToFormula_not, Formula.realize_not, GFFormula.realize_not, ih g]
  | and φ ψ ihφ ihψ =>
    simp only [gfToFormula_and, Formula.realize_inf, GFFormula.realize_and, ihφ g, ihψ g]
  | existsGuarded Y G φ ih =>
    let e : ↥Y ≃ Fin Y.card :=
      (Fintype.equivFin ↥Y).trans (finCongr (Fintype.card_coe Y))
    let ρ : Var → Var ⊕ Fin Y.card :=
      fun z ↦ if hz : z ∈ Y then
        Sum.inr (Fin.cast (Fintype.card_coe Y) (Fintype.equivFin ↥Y ⟨z, hz⟩))
      else Sum.inl z
    rw [gfToFormula_existsGuarded, BoundedFormula.realize_exs,
      GFFormula.realize_existsGuarded]
    constructor
    · rintro ⟨xs, hxs⟩
      rw [BoundedFormula.realize_relabel] at hxs
      have hsub : ((G.R.formula (fun i ↦ Term.var (G.ts i))) ⊓ gfToFormula φ).Realize
          (Sum.elim g xs ∘ ρ) := by
        simpa [Formula.Realize, Subsingleton.elim
          (xs ∘ (Fin.natAdd Y.card : Fin 0 → Fin Y.card)) default] using hxs
      rw [Formula.realize_inf, Formula.realize_rel, ih] at hsub
      refine ⟨Sum.elim g xs ∘ ρ, fun z hz ↦ ?_, hsub.1, hsub.2⟩
      dsimp only [Function.comp_apply, ρ]
      split_ifs
      rfl
    · rintro ⟨g', hg', hG, hφ⟩
      refine ⟨fun i ↦ g' (e.symm i).1, ?_⟩
      have hComp : Sum.elim g (fun i ↦ g' (e.symm i).1) ∘ ρ = g' := funext fun z ↦ by
        dsimp only [Function.comp_apply, ρ]
        split_ifs with hz
        · change g' (e.symm (e ⟨z, hz⟩)).1 = g' z
          rw [Equiv.symm_apply_apply]
        · exact (hg' z hz).symm
      rw [BoundedFormula.realize_relabel]
      have hsub : ((G.R.formula (fun i ↦ Term.var (G.ts i))) ⊓ gfToFormula φ).Realize
          (Sum.elim g (fun i ↦ g' (e.symm i).1) ∘ ρ) := by
        rw [hComp, Formula.realize_inf, Formula.realize_rel, ih]
        exact ⟨hG, hφ⟩
      simpa [Formula.Realize, Subsingleton.elim
        ((fun i ↦ g' (e.symm i).1) ∘ (Fin.natAdd Y.card : Fin 0 → Fin Y.card)) default] using hsub

private theorem varFinsetLeft_relabel_aux {α β : Type*} [DecidableEq α] [DecidableEq β]
    {m k : ℕ} (ρ : α → β ⊕ Fin m) (t : L.Term (α ⊕ Fin k)) {v : β}
    (hv : v ∈ (t.relabel (BoundedFormula.relabelAux ρ k)).varFinsetLeft) :
    ∃ x ∈ t.varFinsetLeft, ρ x = Sum.inl v := by
  induction t with
  | var x =>
    cases x with
    | inl a =>
      cases hρ : ρ a with
      | inl b =>
        have hEq : v = b := by
          simpa [Term.relabel, BoundedFormula.relabelAux, hρ] using hv
        exact ⟨a, by simp, hEq ▸ hρ⟩
      | inr j =>
        simp [Term.relabel, BoundedFormula.relabelAux, hρ] at hv
    | inr j =>
      simp [Term.relabel, BoundedFormula.relabelAux] at hv
  | func f ts ih =>
    simp only [Term.relabel, Term.varFinsetLeft, Finset.mem_biUnion, Finset.mem_univ,
      true_and] at hv
    rcases hv with ⟨i, hi⟩
    rcases ih i hi with ⟨x, hx, hρ⟩
    exact ⟨x, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩, hρ⟩

private theorem freeVarFinset_relabel_subset {α β : Type*} [DecidableEq α] [DecidableEq β]
    {m k : ℕ} (ρ : α → β ⊕ Fin m) (ψ : L.BoundedFormula α k) {v : β}
    (hv : v ∈ (ψ.relabel ρ).freeVarFinset) :
    ∃ x ∈ ψ.freeVarFinset, ρ x = Sum.inl v := by
  induction ψ with
  | falsum => simp at hv
  | equal t₁ t₂ =>
    simp only [BoundedFormula.relabel, BoundedFormula.mapTermRel,
      BoundedFormula.freeVarFinset, Finset.mem_union] at hv
    rcases hv with h₁ | h₂
    · rcases varFinsetLeft_relabel_aux ρ t₁ h₁ with ⟨x, hx, hρ⟩
      exact ⟨x, Finset.mem_union_left _ hx, hρ⟩
    · rcases varFinsetLeft_relabel_aux ρ t₂ h₂ with ⟨x, hx, hρ⟩
      exact ⟨x, Finset.mem_union_right _ hx, hρ⟩
  | rel R ts =>
    simp only [BoundedFormula.relabel, BoundedFormula.mapTermRel,
      BoundedFormula.freeVarFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at hv
    rcases hv with ⟨i, hi⟩
    rcases varFinsetLeft_relabel_aux ρ (ts i) hi with ⟨x, hx, hρ⟩
    exact ⟨x, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩, hρ⟩
  | imp ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [BoundedFormula.relabel_imp, BoundedFormula.freeVarFinset,
      Finset.mem_union] at hv
    rcases hv with h₁ | h₂
    · rcases ih₁ h₁ with ⟨x, hx, hρ⟩
      exact ⟨x, Finset.mem_union_left _ hx, hρ⟩
    · rcases ih₂ h₂ with ⟨x, hx, hρ⟩
      exact ⟨x, Finset.mem_union_right _ hx, hρ⟩
  | all ψ ih =>
    simp only [BoundedFormula.relabel_all, BoundedFormula.freeVarFinset] at hv
    rcases ih hv with ⟨x, hx, hρ⟩
    exact ⟨x, hx, hρ⟩

private theorem freeVarFinset_exs {α : Type*} [DecidableEq α] :
    ∀ {n : ℕ} (ψ : L.BoundedFormula α n), ψ.exs.freeVarFinset = ψ.freeVarFinset
  | 0, _ => rfl
  | _ + 1, ψ => by
    simp only [BoundedFormula.exs, freeVarFinset_exs, BoundedFormula.ex,
      BoundedFormula.not, BoundedFormula.freeVarFinset, Finset.union_empty]

/-- Every free variable of `gfToFormula φ` belongs to `φ.freeVars`. -/
theorem freeVarFinset_gfToFormula_subset [DecidableEq Var] (φ : GFFormula L Var) :
    (gfToFormula φ).freeVarFinset ⊆ φ.freeVars := by
  induction φ with
  | top => simp
  | rel R ts =>
    intro v hv
    simp only [gfToFormula_rel, Relations.formula, Relations.boundedFormula,
      BoundedFormula.freeVarFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Term.relabel, Term.varFinsetLeft, Finset.mem_singleton] at hv
    rcases hv with ⟨i, rfl⟩
    exact Finset.mem_image_of_mem ts (Finset.mem_univ i)
  | not φ ih =>
    simpa [gfToFormula_not, BoundedFormula.not] using ih
  | and φ ψ ihφ ihψ =>
    intro v hv
    simp only [gfToFormula_and] at hv
    have hv' : v ∈ (gfToFormula φ).freeVarFinset ∨ v ∈ (gfToFormula ψ).freeVarFinset := by
      simpa [Min.min, BoundedFormula.not] using hv
    exact hv'.elim (fun h ↦ Finset.mem_union_left _ (ihφ h))
      (fun h ↦ Finset.mem_union_right _ (ihψ h))
  | existsGuarded Y G φ ih =>
    intro v hv
    rw [gfToFormula_existsGuarded, freeVarFinset_exs (n := Y.card)] at hv
    rcases freeVarFinset_relabel_subset _ _ hv with ⟨x, hx, hρ⟩
    have hvNe : x ∉ Y ∧ x = v := by
      by_cases hxY : x ∈ Y
      · exact False.elim (by simp [hxY] at hρ)
      · simp only [hxY, ↓reduceDIte, Sum.inl.injEq] at hρ
        exact ⟨hxY, hρ⟩
    rcases hvNe with ⟨hxY, rfl⟩
    have hx' : x ∈ G.vars ∪ φ.freeVars := by
      have hxUnion : x ∈ (G.R.formula (fun i ↦ Term.var (G.ts i))).freeVarFinset ∨
          x ∈ (gfToFormula φ).freeVarFinset := by
        simpa [Min.min, BoundedFormula.not] using hx
      rcases hxUnion with hG | hφ
      · refine Finset.mem_union_left _ ?_
        simp only [Relations.formula, Relations.boundedFormula, BoundedFormula.freeVarFinset,
          Finset.mem_biUnion, Finset.mem_univ, true_and, Term.relabel, Term.varFinsetLeft,
          Finset.mem_singleton] at hG
        rcases hG with ⟨i, rfl⟩
        exact G.ts_mem_vars i
      · exact Finset.mem_union_right _ (ih hφ)
    exact Finset.mem_sdiff.mpr ⟨hx', hxY⟩

section WithConsts

variable {C : Type w} [DecidableEq C]

private def gfNatFreeVars (φ : GFFormula L (C ⊕ ℕ)) : Finset ℕ :=
  φ.freeVars.biUnion (Sum.elim (fun _ ↦ ∅) singleton)

private theorem mem_gfNatFreeVars_of_mem_freeVars {φ : GFFormula L (C ⊕ ℕ)} {k : ℕ}
    (hk : Sum.inr k ∈ φ.freeVars) : k ∈ gfNatFreeVars φ :=
  Finset.mem_biUnion.mpr ⟨Sum.inr k, hk, Finset.mem_singleton_self k⟩

/-- Convert a $\mathrm{GF}$ formula over $C \oplus \mathbb{N}$ to an $L[[C]]$-sentence by
existentially quantifying free $\mathbb{N}$-variables and converting $C$-variables to constants. -/
noncomputable def gfToSentenceWithConsts (φ : GFFormula L (C ⊕ ℕ)) : L[[C]].Sentence :=
  let natVars := gfNatFreeVars φ
  let restricted : L.Formula (C ⊕ ↥natVars) :=
    (gfToFormula φ).restrictFreeVar fun v ↦
      match hv : v.1 with
      | Sum.inl c => Sum.inl c
      | Sum.inr k =>
          have hk : k ∈ natVars := mem_gfNatFreeVars_of_mem_freeVars
            (freeVarFinset_gfToFormula_subset φ (hv ▸ v.2))
          Sum.inr ⟨k, hk⟩
  Formula.equivSentence (restricted.iExs ↥natVars)

/-- Realization characterization of `gfToSentenceWithConsts` on the $L$-reduct of any
$L[[C]]$-structure $M$. -/
theorem realize_gfToSentenceWithConsts_iff_reduct
    [L[[C]].Structure M] [Nonempty M] (φ : GFFormula L (C ⊕ ℕ)) :
    M ⊨ gfToSentenceWithConsts φ ↔
      ∃ f : ℕ → M, @GFFormula.Realize L (C ⊕ ℕ) M
        ((L.lhomWithConstants C).reduct M) (Sum.elim (fun c : C ↦ (L.con c : M)) f) φ := by
  let _ : L.Structure M := (L.lhomWithConstants C).reduct M
  let a : C → M := fun c ↦ (L.con c : M)
  let natVars := gfNatFreeVars φ
  unfold gfToSentenceWithConsts
  rw [Formula.realize_equivSentence, Formula.realize_iExs]
  constructor
  · rintro ⟨i, hi⟩
    let f : ℕ → M := fun k ↦ if hk : k ∈ natVars then i ⟨k, hk⟩ else Classical.arbitrary M
    refine ⟨f, ?_⟩
    rw [← realize_gfToFormula]
    rw [Formula.Realize] at hi ⊢
    rw [BoundedFormula.realize_restrictFreeVar (v' := Sum.elim a f) (fun v ↦ ?_)] at hi
    · exact hi
    · rcases v with ⟨x, hx⟩
      cases x with
      | inl c => rfl
      | inr k =>
        have hk : k ∈ natVars := mem_gfNatFreeVars_of_mem_freeVars
          (freeVarFinset_gfToFormula_subset φ hx)
        simp [f, hk]
  · rintro ⟨f, hf⟩
    refine ⟨fun k ↦ f k.1, ?_⟩
    rw [Formula.Realize]
    rw [BoundedFormula.realize_restrictFreeVar (v' := Sum.elim a f) (fun v ↦ ?_)]
    · exact (realize_gfToFormula (Sum.elim a f) φ).mpr hf
    · rcases v with ⟨x, hx⟩
      cases x with
      | inl c => rfl
      | inr k => rfl

/-- Realization characterization of `gfToSentenceWithConsts` when constants are interpreted via
`constantsOn.structure a`. -/
theorem realize_gfToSentenceWithConsts_iff
    [L.Structure M] [Nonempty M] (a : C → M) (φ : GFFormula L (C ⊕ ℕ)) :
    @Sentence.Realize L[[C]] M
        (@Language.withConstantsStructure L M _ C (constantsOn.structure a))
        (gfToSentenceWithConsts φ) ↔
      ∃ f : ℕ → M, φ.Realize (Sum.elim a f) := by
  let _ : (constantsOn C).Structure M := constantsOn.structure a
  exact realize_gfToSentenceWithConsts_iff_reduct φ

/-- Convert a $\mathrm{GF}$ formula over $C \oplus \mathbb{N}$ whose free variables all lie in $C$
to an $L[[C]]$-sentence by replacing $C$-variables with constants. -/
noncomputable def gfClosedToSentence (φ : GFFormula L (C ⊕ ℕ))
    (hFree : (φ.freeVars : Set (C ⊕ ℕ)) ⊆ Sum.inl '' Set.univ) : L[[C]].Sentence :=
  let restricted : L.Formula C :=
    (gfToFormula φ).restrictFreeVar fun v ↦
      match hv : v.1 with
      | Sum.inl c => c
      | Sum.inr k =>
          False.elim (by
            have hmem : Sum.inr k ∈ φ.freeVars :=
              freeVarFinset_gfToFormula_subset φ (hv ▸ v.2)
            rcases hFree hmem with ⟨c, _, hc⟩
            cases hc)
  Formula.equivSentence restricted

/-- Realization characterization of `gfClosedToSentence` on the $L$-reduct of any
$L[[C]]$-structure $M$. -/
theorem realize_gfClosedToSentence_iff_reduct
    [L[[C]].Structure M]
    (φ : GFFormula L (C ⊕ ℕ))
    (hFree : (φ.freeVars : Set (C ⊕ ℕ)) ⊆ Sum.inl '' Set.univ) (f : ℕ → M) :
    M ⊨ gfClosedToSentence φ hFree ↔
      @GFFormula.Realize L (C ⊕ ℕ) M ((L.lhomWithConstants C).reduct M)
        (Sum.elim (fun c : C ↦ (L.con c : M)) f) φ := by
  let _ : L.Structure M := (L.lhomWithConstants C).reduct M
  let a : C → M := fun c ↦ (L.con c : M)
  unfold gfClosedToSentence
  rw [Formula.realize_equivSentence, Formula.Realize]
  rw [BoundedFormula.realize_restrictFreeVar (v' := Sum.elim a f) (fun v ↦ ?_)]
  · exact realize_gfToFormula (Sum.elim a f) φ
  · rcases v with ⟨x, hx⟩
    cases x with
    | inl c => rfl
    | inr k =>
      exfalso
      rcases hFree (freeVarFinset_gfToFormula_subset φ hx) with ⟨c, _, hc⟩
      cases hc

/-- Realization characterization of `gfClosedToSentence` when constants are interpreted via
`constantsOn.structure a`. -/
theorem realize_gfClosedToSentence_iff
    [L.Structure M] (a : C → M) (φ : GFFormula L (C ⊕ ℕ))
    (hFree : (φ.freeVars : Set (C ⊕ ℕ)) ⊆ Sum.inl '' Set.univ) (f : ℕ → M) :
    @Sentence.Realize L[[C]] M
        (@Language.withConstantsStructure L M _ C (constantsOn.structure a))
        (gfClosedToSentence φ hFree) ↔
      φ.Realize (Sum.elim a f) := by
  let _ : (constantsOn C).Structure M := constantsOn.structure a
  exact realize_gfClosedToSentence_iff_reduct φ hFree f

/-- Realization characterization of `gfClosedToSentence` at an arbitrary assignment
`g : C ⊕ ℕ → M`. -/
theorem realize_gfClosedToSentence_iff_of_assignment
    [L.Structure M] (g : C ⊕ ℕ → M) (φ : GFFormula L (C ⊕ ℕ))
    (hFree : (φ.freeVars : Set (C ⊕ ℕ)) ⊆ Sum.inl '' Set.univ) :
    @Sentence.Realize L[[C]] M
        (@Language.withConstantsStructure L M _ C (constantsOn.structure (g ∘ Sum.inl)))
        (gfClosedToSentence φ hFree) ↔
      φ.Realize g := by
  rw [realize_gfClosedToSentence_iff (g ∘ Sum.inl) φ hFree (g ∘ Sum.inr)]
  have hEq : Sum.elim (g ∘ Sum.inl) (g ∘ Sum.inr) = g := funext fun x ↦ by cases x <;> rfl
  rw [hEq]

/-- Transfer from unsatisfiability of `{gfToSentenceWithConsts φ, (gfClosedToSentence χ hFree).not}`
to universal semantic entailment across arbitrary universes. -/
theorem entails_of_not_isSatisfiable_gfToSentenceWithConsts_not_gfClosed
    {φ χ : GFFormula L (C ⊕ ℕ)} {hFree : (χ.freeVars : Set (C ⊕ ℕ)) ⊆ Sum.inl '' Set.univ}
    (hUnsat : ¬ ({gfToSentenceWithConsts φ, (gfClosedToSentence χ hFree).not} :
      L[[C]].Theory).IsSatisfiable)
    {N : Type z} [L.Structure N] [Nonempty N] (g : C ⊕ ℕ → N) (hφ : φ.Realize g) :
    χ.Realize g := by
  by_contra hχ
  let _ : (constantsOn C).Structure N := constantsOn.structure (g ∘ Sum.inl)
  have _ : N ⊨ ({gfToSentenceWithConsts φ, (gfClosedToSentence χ hFree).not} :
      L[[C]].Theory) := by
    rw [Theory.model_iff]
    intro s hs
    rcases hs with rfl | rfl
    · rw [realize_gfToSentenceWithConsts_iff]
      refine ⟨g ∘ Sum.inr, ?_⟩
      have hEq : Sum.elim (g ∘ Sum.inl) (g ∘ Sum.inr) = g := funext fun x ↦ by cases x <;> rfl
      rwa [hEq]
    · rw [Sentence.realize_not, realize_gfClosedToSentence_iff_of_assignment]
      exact hχ
  exact hUnsat (Theory.Model.isSatisfiable N)

/-- Transfer from unsatisfiability of `{gfClosedToSentence χ hFree, gfToSentenceWithConsts ψ}` to
universal refutation across arbitrary universes. -/
theorem not_realize_of_not_isSatisfiable_gfClosed_gfToSentenceWithConsts
    {χ ψ : GFFormula L (C ⊕ ℕ)} {hFree : (χ.freeVars : Set (C ⊕ ℕ)) ⊆ Sum.inl '' Set.univ}
    (hUnsat : ¬ ({gfClosedToSentence χ hFree, gfToSentenceWithConsts ψ} :
      L[[C]].Theory).IsSatisfiable)
    {N : Type z} [L.Structure N] [Nonempty N] (g : C ⊕ ℕ → N)
    (hχ : χ.Realize g) (hψ : ψ.Realize g) : False := by
  let _ : (constantsOn C).Structure N := constantsOn.structure (g ∘ Sum.inl)
  have _ : N ⊨ ({gfClosedToSentence χ hFree, gfToSentenceWithConsts ψ} :
      L[[C]].Theory) := by
    rw [Theory.model_iff]
    intro s hs
    rcases hs with rfl | rfl
    · exact (realize_gfClosedToSentence_iff_of_assignment g χ hFree).mpr hχ
    · rw [realize_gfToSentenceWithConsts_iff]
      refine ⟨g ∘ Sum.inr, ?_⟩
      have hEq : Sum.elim (g ∘ Sum.inl) (g ∘ Sum.inr) = g := funext fun x ↦ by cases x <;> rfl
      rwa [hEq]
  exact hUnsat (Theory.Model.isSatisfiable N)

end WithConsts

end FOTranslation

section CompactnessDichotomy

private structure ClosedGFSig {L₀ : Language.{u, v}} (C : Type w) [DecidableEq C]
    (S₀ : Set (Σ n, L₀.Relations n)) where
  formula : GFFormula L₀ (C ⊕ ℕ)
  wellGuarded : formula.WellGuarded
  relVocab_subset : formula.relVocab ⊆ S₀
  freeVars_subset : (formula.freeVars : Set (C ⊕ ℕ)) ⊆ Sum.inl '' Set.univ

private noncomputable def ClosedGFSig.toSentence {L₀ : Language.{u, v}} {C : Type w} [DecidableEq C]
    {S₀ : Set (Σ n, L₀.Relations n)} (c : ClosedGFSig C S₀) : L₀[[C]].Sentence :=
  gfClosedToSentence c.formula c.freeVars_subset

private def ClosedGFSig.top {L₀ : Language.{u, v}} (C : Type w) [DecidableEq C]
    (S₀ : Set (Σ n, L₀.Relations n)) : ClosedGFSig C S₀ where
  formula := .top
  wellGuarded := GFFormula.wellGuarded_top
  relVocab_subset := by simp
  freeVars_subset := by simp

private def ClosedGFSig.not {L₀ : Language.{u, v}} {C : Type w} [DecidableEq C]
    {S₀ : Set (Σ n, L₀.Relations n)} (c : ClosedGFSig C S₀) : ClosedGFSig C S₀ where
  formula := .not c.formula
  wellGuarded := c.wellGuarded
  relVocab_subset := c.relVocab_subset
  freeVars_subset := c.freeVars_subset

private def ClosedGFSig.and {L₀ : Language.{u, v}} {C : Type w} [DecidableEq C]
    {S₀ : Set (Σ n, L₀.Relations n)} (c₁ c₂ : ClosedGFSig C S₀) : ClosedGFSig C S₀ where
  formula := .and c₁.formula c₂.formula
  wellGuarded := ⟨c₁.wellGuarded, c₂.wellGuarded⟩
  relVocab_subset := Set.union_subset c₁.relVocab_subset c₂.relVocab_subset
  freeVars_subset := by
    simp only [GFFormula.freeVars_and, Finset.coe_union]
    exact Set.union_subset c₁.freeVars_subset c₂.freeVars_subset

private def ClosedGFSig.conjList {L₀ : Language.{u, v}} (C : Type w) [DecidableEq C]
    (S₀ : Set (Σ n, L₀.Relations n)) : List (ClosedGFSig C S₀) → ClosedGFSig C S₀
  | [] => ClosedGFSig.top C S₀
  | c :: cs => c.and (ClosedGFSig.conjList C S₀ cs)

private theorem realize_conjList_iff_reduct
    {L₀ : Language.{u, v}} {C : Type w} [DecidableEq C]
    {S₀ : Set (Σ n, L₀.Relations n)} {N : Type z}
    [L₀[[C]].Structure N] [Nonempty N] (cs : List (ClosedGFSig C S₀)) :
    N ⊨ (ClosedGFSig.conjList C S₀ cs).toSentence ↔ ∀ c ∈ cs, N ⊨ c.toSentence := by
  let _ : L₀.Structure N := (L₀.lhomWithConstants C).reduct N
  let f₀ : ℕ → N := fun _ ↦ Classical.arbitrary N
  induction cs with
  | nil =>
    simp only [ClosedGFSig.conjList, ClosedGFSig.toSentence,
      realize_gfClosedToSentence_iff_reduct _ _ f₀,
      ClosedGFSig.top, GFFormula.realize_top, List.not_mem_nil, IsEmpty.forall_iff, imp_true_iff]
  | cons c cs ih =>
    simp only [ClosedGFSig.conjList, ClosedGFSig.toSentence,
      realize_gfClosedToSentence_iff_reduct _ _ f₀] at ih ⊢
    change @GFFormula.Realize L₀ (C ⊕ ℕ) N ((L₀.lhomWithConstants C).reduct N) _
      (c.formula.and (ClosedGFSig.conjList C S₀ cs).formula) ↔ _
    simp only [GFFormula.realize_and, ih, List.mem_cons, forall_eq_or_imp]

private theorem realize_not_iff_reduct
    {L₀ : Language.{u, v}} {C : Type w} [DecidableEq C]
    {S₀ : Set (Σ n, L₀.Relations n)} {N : Type z}
    [L₀[[C]].Structure N] [Nonempty N] (c : ClosedGFSig C S₀) :
    N ⊨ c.not.toSentence ↔ ¬ N ⊨ c.toSentence := by
  let f₀ : ℕ → N := fun _ ↦ Classical.arbitrary N
  simp only [ClosedGFSig.toSentence, realize_gfClosedToSentence_iff_reduct _ _ f₀,
    ClosedGFSig.not, GFFormula.realize_not]

private theorem exists_conj_of_unsat_insert
    {L₀ : Language.{u, v}} {C : Type w} [DecidableEq C]
    {S₀ : Set (Σ n, L₀.Relations n)} {P : L₀[[C]].Sentence → Prop}
    {sent : L₀[[C]].Sentence} {F₀ F : Finset L₀[[C]].Sentence}
    (hF_def : ∀ s : L₀[[C]].Sentence, s ∈ F ↔ s ≠ sent ∧ s ∈ F₀)
    (hF₀ : (F₀ : L₀[[C]].Theory) ⊆
      { s : L₀[[C]].Sentence | ∃ c : ClosedGFSig C S₀, s = c.toSentence ∧ P s } ∪ {sent})
    (hUnsat : ¬ Theory.IsSatisfiable (F₀ : L₀[[C]].Theory)) :
    ∃ cs : List (ClosedGFSig C S₀),
      (∀ c ∈ cs, c.toSentence ∈ F ∧ P c.toSentence) ∧
      (∀ s ∈ F, ∃ c ∈ cs, s = c.toSentence) ∧
      ¬ Theory.IsSatisfiable (insert sent (F : L₀[[C]].Theory)) := by
  classical
  have hF_sub : ∀ s ∈ F, ∃ c : ClosedGFSig C S₀, s = c.toSentence ∧ P s := fun s hs ↦ by
    obtain ⟨hne, hs₀⟩ := (hF_def s).mp hs
    rcases hF₀ hs₀ with hP | hEq
    · exact hP
    · exact False.elim (hne (Set.mem_singleton_iff.mp hEq))
  have hF₀_sub : (F₀ : L₀[[C]].Theory) ⊆ insert sent (F : L₀[[C]].Theory) := by
    intro s hs
    by_cases hEq : s = sent
    · exact hEq ▸ Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ((hF_def s).mpr ⟨hEq, hs⟩)
  have hUnsatIns : ¬ Theory.IsSatisfiable (insert sent (F : L₀[[C]].Theory)) :=
    fun h ↦ hUnsat (h.mono hF₀_sub)
  let cs : List (ClosedGFSig C S₀) :=
    F.toList.pmap (fun s hs ↦ Classical.choose (hF_sub s (Finset.mem_toList.mp hs)))
      fun _ hs ↦ hs
  refine ⟨cs, ?_, ?_, hUnsatIns⟩
  · intro c hc
    rcases List.mem_pmap.mp hc with ⟨s, hs, rfl⟩
    have hspec := Classical.choose_spec (hF_sub s (Finset.mem_toList.mp hs))
    refine ⟨?_, ?_⟩
    · rw [← hspec.1]; exact Finset.mem_toList.mp hs
    · rw [← hspec.1]; exact hspec.2
  · intro s hs
    refine ⟨Classical.choose (hF_sub s hs), List.mem_pmap.mpr ⟨s, Finset.mem_toList.mpr hs, rfl⟩,
      ?_⟩
    exact (Classical.choose_spec (hF_sub s hs)).1

/-- **Compactness Double-Model Dichotomy for Guarded Fragments**: given a relational subsignature
$S_0$ and two $\mathrm{GF}$ formulas $\varphi_0, \psi_0$ over $C \oplus \mathbb{N}$,
either there exists a well-guarded $S_0$-formula $\chi$ whose free variables all lie in $C$ that
separates $\varphi_0$ and $\psi_0$ semantically via `L₀[[C]]`-unsatisfiability, or there exist two
$L_0$-structures $M_1, M_2$ with assignments $g_1, g_2$ realizing $\varphi_0$ and $\psi_0$
respectively that satisfy the exact same well-guarded $S_0$-formulas with free variables in $C$. -/
theorem exists_weak_interpolant_or_agreeing_models
    {L₀ : Language.{u, v}} {C : Type w} [DecidableEq C]
    (S₀ : Set (Σ n, L₀.Relations n))
    {φ₀ ψNeg₀ : GFFormula L₀ (C ⊕ ℕ)} :
    (∃ (χ : GFFormula L₀ (C ⊕ ℕ)) (_ : χ.WellGuarded) (_ : χ.relVocab ⊆ S₀)
        (hFree : (χ.freeVars : Set (C ⊕ ℕ)) ⊆ Sum.inl '' Set.univ),
      ¬ ({gfToSentenceWithConsts φ₀, (gfClosedToSentence χ hFree).not} :
          L₀[[C]].Theory).IsSatisfiable ∧
        ¬ ({gfClosedToSentence χ hFree, gfToSentenceWithConsts ψNeg₀} :
          L₀[[C]].Theory).IsSatisfiable) ∨
    (∃ (M₁ M₂ : Type (max u v w)) (_ : L₀.Structure M₁) (_ : L₀.Structure M₂)
        (_ : Nonempty M₁) (_ : Nonempty M₂) (g₁ : C ⊕ ℕ → M₁) (g₂ : C ⊕ ℕ → M₂),
      φ₀.Realize g₁ ∧ ψNeg₀.Realize g₂ ∧
        ∀ (χ : GFFormula L₀ (C ⊕ ℕ)), χ.WellGuarded → χ.relVocab ⊆ S₀ →
          (χ.freeVars : Set (C ⊕ ℕ)) ⊆ Sum.inl '' Set.univ → (χ.Realize g₁ ↔ χ.Realize g₂)) := by
  classical
  let φSent : L₀[[C]].Sentence := gfToSentenceWithConsts φ₀
  let ψSent : L₀[[C]].Sentence := gfToSentenceWithConsts ψNeg₀
  let T_GF : L₀[[C]].Theory :=
    { s : L₀[[C]].Sentence |
      ∃ c : ClosedGFSig C S₀, s = c.toSentence ∧
        ¬ ({φSent, s.not} : L₀[[C]].Theory).IsSatisfiable }
  by_cases hSat₂ : (T_GF ∪ {ψSent} : L₀[[C]].Theory).IsSatisfiable
  · right
    rcases hSat₂ with ⟨M₂'⟩
    let _ : Nonempty M₂' := M₂'.nonempty'
    let _ : L₀[[C]].Structure M₂' := M₂'.struc
    have hψ₂ : (M₂' : Type (max u v w)) ⊨ ψSent :=
      Theory.realize_sentence_of_mem (T_GF ∪ {ψSent})
        (Set.mem_union_right _ (Set.mem_singleton _))
    rw [realize_gfToSentenceWithConsts_iff_reduct] at hψ₂
    rcases hψ₂ with ⟨f₂, hf₂⟩
    let a₂ : C → M₂' := fun c ↦ (L₀.con c : M₂')
    let g₂ : C ⊕ ℕ → M₂' := Sum.elim a₂ f₂
    have _ : (M₂' : Type (max u v w)) ⊨ T_GF :=
      Theory.Model.mono M₂'.is_model Set.subset_union_left
    let Th₂ : L₀[[C]].Theory :=
      { s : L₀[[C]].Sentence |
        ∃ c : ClosedGFSig C S₀, s = c.toSentence ∧ (M₂' : Type (max u v w)) ⊨ s }
    have hSat₁ : (Th₂ ∪ {φSent} : L₀[[C]].Theory).IsSatisfiable := by
      rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]
      intro U₀ hU₀
      by_contra hUnsatU₀
      obtain ⟨cs, hcs_mem, hU_eq, hUnsatIns⟩ := exists_conj_of_unsat_insert
        (F := U₀.erase φSent) (fun s ↦ Finset.mem_erase) hU₀ hUnsatU₀
      let cConj := ClosedGFSig.conjList C S₀ cs
      have hUnsatPair : ¬ ({φSent, cConj.not.toSentence.not} : L₀[[C]].Theory).IsSatisfiable := by
        rintro ⟨N⟩
        let _ : Nonempty N := N.nonempty'
        let _ : L₀[[C]].Structure N := N.struc
        have hNφ : (N : Type (max u v w)) ⊨ φSent :=
          Theory.realize_sentence_of_mem ({φSent, cConj.not.toSentence.not} : L₀[[C]].Theory)
            (Set.mem_insert _ _)
        have hNconjNot : (N : Type (max u v w)) ⊨ cConj.not.toSentence.not :=
          Theory.realize_sentence_of_mem ({φSent, cConj.not.toSentence.not} : L₀[[C]].Theory)
            (Set.mem_insert_of_mem _ (Set.mem_singleton _))
        rw [Sentence.realize_not, realize_not_iff_reduct, not_not,
          realize_conjList_iff_reduct] at hNconjNot
        have _ : (N : Type (max u v w)) ⊨ insert φSent
            ((U₀.erase φSent : Finset L₀[[C]].Sentence) : L₀[[C]].Theory) := by
          rw [Theory.model_insert_iff, Theory.model_iff]
          refine ⟨hNφ, fun s hs ↦ ?_⟩
          rcases hU_eq s hs with ⟨c, hc, rfl⟩
          exact hNconjNot c hc
        exact hUnsatIns (Theory.Model.isSatisfiable (N : Type (max u v w)))
      have hInT : cConj.not.toSentence ∈ T_GF := ⟨cConj.not, rfl, hUnsatPair⟩
      have hM₂_not : (M₂' : Type (max u v w)) ⊨ cConj.not.toSentence :=
        Theory.realize_sentence_of_mem T_GF hInT
      rw [realize_not_iff_reduct, realize_conjList_iff_reduct] at hM₂_not
      exact hM₂_not fun c hc ↦ (hcs_mem c hc).2
    rcases hSat₁ with ⟨M₁'⟩
    let _ : Nonempty M₁' := M₁'.nonempty'
    let _ : L₀[[C]].Structure M₁' := M₁'.struc
    have hφ₁ : (M₁' : Type (max u v w)) ⊨ φSent :=
      Theory.realize_sentence_of_mem (Th₂ ∪ {φSent})
        (Set.mem_union_right _ (Set.mem_singleton _))
    rw [realize_gfToSentenceWithConsts_iff_reduct] at hφ₁
    rcases hφ₁ with ⟨f₁, hf₁⟩
    let a₁ : C → M₁' := fun c ↦ (L₀.con c : M₁')
    let g₁ : C ⊕ ℕ → M₁' := Sum.elim a₁ f₁
    have _ : (M₁' : Type (max u v w)) ⊨ Th₂ :=
      Theory.Model.mono M₁'.is_model Set.subset_union_left
    refine ⟨M₁', M₂', (L₀.lhomWithConstants C).reduct M₁',
      (L₀.lhomWithConstants C).reduct M₂', M₁'.nonempty', M₂'.nonempty', g₁, g₂, hf₁, hf₂, ?_⟩
    intro χ hWell hRel hFree
    let c : ClosedGFSig C S₀ := ⟨χ, hWell, hRel, hFree⟩
    constructor
    · intro hχ₁
      by_contra hχ₂
      have hM₂_not : (M₂' : Type (max u v w)) ⊨ c.not.toSentence := by
        rw [realize_not_iff_reduct]
        change ¬ (M₂' : Type (max u v w)) ⊨ gfClosedToSentence χ hFree
        rw [realize_gfClosedToSentence_iff_reduct χ hFree f₂]
        exact hχ₂
      have hInTh : c.not.toSentence ∈ Th₂ := ⟨c.not, rfl, hM₂_not⟩
      have hM₁_not : (M₁' : Type (max u v w)) ⊨ c.not.toSentence :=
        Theory.realize_sentence_of_mem Th₂ hInTh
      rw [realize_not_iff_reduct] at hM₁_not
      apply hM₁_not
      change (M₁' : Type (max u v w)) ⊨ gfClosedToSentence χ hFree
      rwa [realize_gfClosedToSentence_iff_reduct χ hFree f₁]
    · intro hχ₂
      have hM₂_yes : (M₂' : Type (max u v w)) ⊨ c.toSentence := by
        change (M₂' : Type (max u v w)) ⊨ gfClosedToSentence χ hFree
        rwa [realize_gfClosedToSentence_iff_reduct χ hFree f₂]
      have hInTh : c.toSentence ∈ Th₂ := ⟨c, rfl, hM₂_yes⟩
      have hM₁_yes : (M₁' : Type (max u v w)) ⊨ c.toSentence :=
        Theory.realize_sentence_of_mem Th₂ hInTh
      change (M₁' : Type (max u v w)) ⊨ gfClosedToSentence χ hFree at hM₁_yes
      rwa [realize_gfClosedToSentence_iff_reduct χ hFree f₁] at hM₁_yes
  · left
    rw [Theory.isSatisfiable_iff_isFinitelySatisfiable, Theory.IsFinitelySatisfiable] at hSat₂
    push Not at hSat₂
    rcases hSat₂ with ⟨F₀, hF₀, hUnsatF₀⟩
    obtain ⟨cs, hcs_mem, hF_eq, hUnsatIns⟩ := exists_conj_of_unsat_insert
      (F := F₀.erase ψSent) (fun s ↦ Finset.mem_erase) hF₀ hUnsatF₀
    let cConj := ClosedGFSig.conjList C S₀ cs
    refine ⟨cConj.formula, cConj.wellGuarded, cConj.relVocab_subset, cConj.freeVars_subset,
      ?_, ?_⟩
    · rintro ⟨N⟩
      let _ : Nonempty N := N.nonempty'
      let _ : L₀[[C]].Structure N := N.struc
      have hN := (Theory.model_iff _).mp N.is_model
      have hNφ : (N : Type (max u v w)) ⊨ φSent := hN _ (Set.mem_insert _ _)
      have hNconjNot : (N : Type (max u v w)) ⊨ cConj.toSentence.not :=
        hN _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      rw [Sentence.realize_not, realize_conjList_iff_reduct] at hNconjNot
      push Not at hNconjNot
      rcases hNconjNot with ⟨c, hc, hNcNot⟩
      have _ : (N : Type (max u v w)) ⊨ ({φSent, c.toSentence.not} : L₀[[C]].Theory) := by
        rw [Theory.model_insert_iff, Theory.model_singleton_iff, Sentence.realize_not]
        exact ⟨hNφ, hNcNot⟩
      exact (hcs_mem c hc).2 (Theory.Model.isSatisfiable (N : Type (max u v w)))
    · rintro ⟨N⟩
      let _ : Nonempty N := N.nonempty'
      let _ : L₀[[C]].Structure N := N.struc
      have hN := (Theory.model_iff _).mp N.is_model
      have hNconj : (N : Type (max u v w)) ⊨ cConj.toSentence := hN _ (Set.mem_insert _ _)
      have hNψ : (N : Type (max u v w)) ⊨ ψSent :=
        hN _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      rw [realize_conjList_iff_reduct] at hNconj
      have _ : (N : Type (max u v w)) ⊨ insert ψSent
          ((F₀.erase ψSent : Finset L₀[[C]].Sentence) : L₀[[C]].Theory) := by
        rw [Theory.model_insert_iff, Theory.model_iff]
        refine ⟨hNψ, fun s hs ↦ ?_⟩
        rcases hF_eq s hs with ⟨c, hc, rfl⟩
        exact hNconj c hc
      exact hUnsatIns (Theory.Model.isSatisfiable (N : Type (max u v w)))

end CompactnessDichotomy

end PaperLib.ModelTheory.GuardedFragment
