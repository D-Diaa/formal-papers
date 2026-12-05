module

public import PaperLib.ModelTheory.GuardedFragment.Defs

/-!
# Scott Normal Form for the Guarded Fragment

This module develops the syntactic size (`gfSize`), quantifier depth (`gfQuantDepth`), and Scott
normal form predicate (`IsScottNormalForm`) for formulas of the equality-free Guarded Fragment
($\mathrm{GF}$), along with a constructive, variable-preserving Tseitin flattening translation
`GFFormula.toScottNormalForm` into the relation-expanded language `GFFormula.snfLang L`.

## Main declarations

- `FirstOrder.Language.GFFormula.gfSize`: AST size of a $\mathrm{GF}$ formula (counting atomic
  guards inside $\exists Y\,(G \land \varphi)$), with `_def`, per-constructor `@[simp, grind =]`
  lemmas, and positivity (`gfSize_pos`).
- `FirstOrder.Language.GFFormula.gfQuantDepth`,
  `FirstOrder.Language.GFFormula.IsScottNormalForm`: quantifier nesting depth of a $\mathrm{GF}$
  formula and the Scott normal form predicate $\mathrm{qd}(\varphi) \le 2$.
- `FirstOrder.Language.GFFormula.snfLang`: relation-only language expansion adding fresh Tseitin
  relation symbols `ULift.{v} ℕ` while preserving function symbols and language universes.
- `FirstOrder.Language.GFFormula.mapRel`: relational signature morphism lifting on $\mathrm{GF}$
  formulas, preserving satisfaction (`realize_mapRel`), `WellGuarded`, `freeVars`, `maxGuardCard`,
  `gfSize`, and `gfQuantDepth`.
- `FirstOrder.Language.GFFormula.gfBigAnd`: finite list conjunction over $\mathrm{GF}$ formulas,
  with satisfaction, well-guardedness, free-variable, quantifier-depth, guard-width, and size
  lemmas.
- `FirstOrder.Language.GFFormula.snfStep`,
  `FirstOrder.Language.GFFormula.toScottNormalForm`: constructive Tseitin normal-form translation
  preserving variables and guard width, yielding a well-guarded formula of quantifier depth
  $\le 2$ and linear size $\le 9 \cdot \mathrm{gfSize}(\varphi)$ that is equisatisfiable with
  the original well-guarded formula (`isSatisfiable_iff_toScottNormalForm_isSatisfiable`).
- `FirstOrder.Language.GFFormula.exists_scottNormalForm_witness_depth_three`: non-vacuity witness
  on a nested depth-$3$ well-guarded formula whose translation has quantifier depth $\le 2$ and
  preserves well-guardedness and satisfiability.
-/

public section

namespace FirstOrder.Language

universe u v u' v' w' z

namespace GFFormula

section SizeAndDepth

variable {L : Language.{u, v}} {Var : Type w'}

/-- Syntactic AST size of a $\mathrm{GF}$ formula $\varphi$, counting each node and giving weight
$2$ to $\exists Y\,(G \land \varphi)$ (one for the quantifier and one for its atomic guard $G$). -/
def gfSize : GFFormula L Var → ℕ
  | .top => 1
  | .rel _ _ => 1
  | .not φ => φ.gfSize + 1
  | .and φ ψ => φ.gfSize + ψ.gfSize + 1
  | .existsGuarded _ _ φ => φ.gfSize + 2

theorem gfSize_def (φ : GFFormula L Var) :
    φ.gfSize = match φ with
      | .top => 1
      | .rel _ _ => 1
      | .not ψ => ψ.gfSize + 1
      | .and ψ₁ ψ₂ => ψ₁.gfSize + ψ₂.gfSize + 1
      | .existsGuarded _ _ ψ => ψ.gfSize + 2 := by
  cases φ <;> rfl

@[simp, grind =] theorem gfSize_top : (.top : GFFormula L Var).gfSize = 1 := by rfl

@[simp, grind =] theorem gfSize_rel {n : ℕ} (R : L.Relations n) (ts : Fin n → Var) :
    (rel R ts).gfSize = 1 := by rfl

@[simp, grind =] theorem gfSize_not (φ : GFFormula L Var) : (not φ).gfSize = φ.gfSize + 1 := by
  rfl

@[simp, grind =] theorem gfSize_and (φ ψ : GFFormula L Var) :
    (and φ ψ).gfSize = φ.gfSize + ψ.gfSize + 1 := by rfl

@[simp, grind =] theorem gfSize_existsGuarded (Y : Finset Var) (G : GFGuard L Var)
    (φ : GFFormula L Var) : (existsGuarded Y G φ).gfSize = φ.gfSize + 2 := by rfl

@[simp, grind =] theorem gfSize_bot : (bot : GFFormula L Var).gfSize = 2 := by rfl

@[simp, grind =] theorem gfSize_or (φ ψ : GFFormula L Var) :
    (φ.or ψ).gfSize = φ.gfSize + ψ.gfSize + 4 := by
  rw [or_def]; simp only [gfSize_not, gfSize_and]; omega

@[simp, grind =] theorem gfSize_imp (φ ψ : GFFormula L Var) :
    (φ.imp ψ).gfSize = φ.gfSize + ψ.gfSize + 3 := by
  rw [imp_def]; simp only [gfSize_not, gfSize_and]; omega

@[simp, grind =] theorem gfSize_iff (φ ψ : GFFormula L Var) :
    (φ.iff ψ).gfSize = 2 * φ.gfSize + 2 * ψ.gfSize + 7 := by
  rw [iff_def]; simp only [gfSize_and, gfSize_imp]; omega

@[simp, grind =] theorem gfSize_forallGuarded (Y : Finset Var) (G : GFGuard L Var)
    (φ : GFFormula L Var) : (forallGuarded Y G φ).gfSize = φ.gfSize + 4 := by
  rw [forallGuarded_def]; simp only [gfSize_not, gfSize_existsGuarded]

/-- Every $\mathrm{GF}$ formula has strictly positive syntactic size. -/
theorem gfSize_pos (φ : GFFormula L Var) : 0 < φ.gfSize := by
  cases φ <;> simp only [gfSize_top, gfSize_rel, gfSize_not, gfSize_and, gfSize_existsGuarded] <;>
    omega

/-- Guarded quantifier nesting depth of a $\mathrm{GF}$ formula. -/
def gfQuantDepth : GFFormula L Var → ℕ
  | .top => 0
  | .rel _ _ => 0
  | .not φ => φ.gfQuantDepth
  | .and φ ψ => max φ.gfQuantDepth ψ.gfQuantDepth
  | .existsGuarded _ _ φ => φ.gfQuantDepth + 1

theorem gfQuantDepth_def (φ : GFFormula L Var) :
    φ.gfQuantDepth = match φ with
      | .top => 0
      | .rel _ _ => 0
      | .not ψ => ψ.gfQuantDepth
      | .and ψ₁ ψ₂ => max ψ₁.gfQuantDepth ψ₂.gfQuantDepth
      | .existsGuarded _ _ ψ => ψ.gfQuantDepth + 1 := by
  cases φ <;> rfl

@[simp, grind =] theorem gfQuantDepth_top : (.top : GFFormula L Var).gfQuantDepth = 0 := by rfl

@[simp, grind =] theorem gfQuantDepth_rel {n : ℕ} (R : L.Relations n) (ts : Fin n → Var) :
    (rel R ts).gfQuantDepth = 0 := by rfl

@[simp, grind =] theorem gfQuantDepth_not (φ : GFFormula L Var) :
    (not φ).gfQuantDepth = φ.gfQuantDepth := by rfl

@[simp, grind =] theorem gfQuantDepth_and (φ ψ : GFFormula L Var) :
    (and φ ψ).gfQuantDepth = max φ.gfQuantDepth ψ.gfQuantDepth := by rfl

@[simp, grind =] theorem gfQuantDepth_existsGuarded (Y : Finset Var) (G : GFGuard L Var)
    (φ : GFFormula L Var) :
    (existsGuarded Y G φ).gfQuantDepth = φ.gfQuantDepth + 1 := by rfl

@[simp, grind =] theorem gfQuantDepth_bot : (bot : GFFormula L Var).gfQuantDepth = 0 := by rfl

@[simp, grind =] theorem gfQuantDepth_or (φ ψ : GFFormula L Var) :
    (φ.or ψ).gfQuantDepth = max φ.gfQuantDepth ψ.gfQuantDepth := by
  rw [or_def]; simp only [gfQuantDepth_not, gfQuantDepth_and]

@[simp, grind =] theorem gfQuantDepth_imp (φ ψ : GFFormula L Var) :
    (φ.imp ψ).gfQuantDepth = max φ.gfQuantDepth ψ.gfQuantDepth := by
  rw [imp_def]; simp only [gfQuantDepth_not, gfQuantDepth_and]

@[simp, grind =] theorem gfQuantDepth_iff (φ ψ : GFFormula L Var) :
    (φ.iff ψ).gfQuantDepth = max φ.gfQuantDepth ψ.gfQuantDepth := by
  rw [iff_def]; simp only [gfQuantDepth_and, gfQuantDepth_imp, max_comm, max_self]

@[simp, grind =] theorem gfQuantDepth_forallGuarded (Y : Finset Var) (G : GFGuard L Var)
    (φ : GFFormula L Var) :
    (forallGuarded Y G φ).gfQuantDepth = φ.gfQuantDepth + 1 := by
  rw [forallGuarded_def]; simp only [gfQuantDepth_not, gfQuantDepth_existsGuarded]

/-- A $\mathrm{GF}$ formula is in *Scott normal form* if its quantifier nesting depth is at most
$2$. -/
def IsScottNormalForm (φ : GFFormula L Var) : Prop := φ.gfQuantDepth ≤ 2

theorem isScottNormalForm_def (φ : GFFormula L Var) :
    φ.IsScottNormalForm ↔ φ.gfQuantDepth ≤ 2 := by rfl

@[simp] theorem isScottNormalForm_iff (φ : GFFormula L Var) :
    φ.IsScottNormalForm ↔ φ.gfQuantDepth ≤ 2 := by rfl

end SizeAndDepth

section DerivedHelpers

variable {L : Language.{u, v}} {Var : Type w'} [DecidableEq Var]

private lemma wellGuarded_imp (φ ψ : GFFormula L Var) :
    (φ.imp ψ).WellGuarded ↔ φ.WellGuarded ∧ ψ.WellGuarded := by
  rw [imp_def]; simp only [wellGuarded_not, wellGuarded_and]

private lemma wellGuarded_forallGuarded (Y : Finset Var) (G : GFGuard L Var)
    (φ : GFFormula L Var) :
    (forallGuarded Y G φ).WellGuarded ↔
      φ.freeVars ⊆ G.vars ∧ Y ⊆ G.vars ∧ φ.WellGuarded := by
  rw [forallGuarded_def]; simp only [wellGuarded_not, wellGuarded_existsGuarded, freeVars_not]

private lemma maxGuardCard_imp (φ ψ : GFFormula L Var) :
    (φ.imp ψ).maxGuardCard = max φ.maxGuardCard ψ.maxGuardCard := by
  rw [imp_def]; simp only [maxGuardCard_not, maxGuardCard_and]

private lemma maxGuardCard_forallGuarded (Y : Finset Var) (G : GFGuard L Var)
    (φ : GFFormula L Var) :
    (forallGuarded Y G φ).maxGuardCard = max G.vars.card φ.maxGuardCard := by
  rw [forallGuarded_def]; simp only [maxGuardCard_not, maxGuardCard_existsGuarded]

end DerivedHelpers

section SNFLanguage

/-- Relation-expanded language `snfLang L` extending `L.Relations n` with a countable supply
`ULift.{v} ℕ` of fresh Tseitin relation symbols at every arity $n$ without altering universes. -/
abbrev snfLang (L : Language.{u, v}) : Language.{u, v} where
  Functions := L.Functions
  Relations n := L.Relations n ⊕ ULift.{v} ℕ

theorem snfLang_functions (L : Language.{u, v}) (n : ℕ) :
    (snfLang L).Functions n = L.Functions n := rfl

theorem snfLang_relations (L : Language.{u, v}) (n : ℕ) :
    (snfLang L).Relations n = (L.Relations n ⊕ ULift.{v} ℕ) := rfl

end SNFLanguage

section MapRel

variable {L : Language.{u, v}} {L' : Language.{u', v'}} {Var : Type w'}

/-- Relational signature lifting on $\mathrm{GF}$ formulas along a family of maps
$f : \forall \{n : \mathbb{N}\},\ L.\mathrm{Relations}\ n \to L'.\mathrm{Relations}\ n$. -/
def mapRel (f : ∀ {n : ℕ}, L.Relations n → L'.Relations n) :
    GFFormula L Var → GFFormula L' Var
  | .top => .top
  | .rel R ts => .rel (f R) ts
  | .not φ => .not (φ.mapRel f)
  | .and φ ψ => .and (φ.mapRel f) (ψ.mapRel f)
  | .existsGuarded Y G φ => .existsGuarded Y ⟨G.n, f G.R, G.ts⟩ (φ.mapRel f)

theorem mapRel_def (f : ∀ {n : ℕ}, L.Relations n → L'.Relations n) (φ : GFFormula L Var) :
    φ.mapRel f = match φ with
      | .top => .top
      | .rel R ts => .rel (f R) ts
      | .not ψ => .not (ψ.mapRel f)
      | .and ψ₁ ψ₂ => .and (ψ₁.mapRel f) (ψ₂.mapRel f)
      | .existsGuarded Y G ψ => .existsGuarded Y ⟨G.n, f G.R, G.ts⟩ (ψ.mapRel f) := by
  cases φ <;> rfl

@[simp, grind =] theorem mapRel_top (f : ∀ {n : ℕ}, L.Relations n → L'.Relations n) :
    (.top : GFFormula L Var).mapRel f = .top := by rfl

@[simp, grind =] theorem mapRel_rel (f : ∀ {n : ℕ}, L.Relations n → L'.Relations n)
    {n : ℕ} (R : L.Relations n) (ts : Fin n → Var) :
    (rel R ts).mapRel f = .rel (f R) ts := by rfl

@[simp, grind =] theorem mapRel_not (f : ∀ {n : ℕ}, L.Relations n → L'.Relations n)
    (φ : GFFormula L Var) : (not φ).mapRel f = .not (φ.mapRel f) := by rfl

@[simp, grind =] theorem mapRel_and (f : ∀ {n : ℕ}, L.Relations n → L'.Relations n)
    (φ ψ : GFFormula L Var) : (and φ ψ).mapRel f = .and (φ.mapRel f) (ψ.mapRel f) := by rfl

@[simp, grind =] theorem mapRel_existsGuarded (f : ∀ {n : ℕ}, L.Relations n → L'.Relations n)
    (Y : Finset Var) (G : GFGuard L Var) (φ : GFFormula L Var) :
    (existsGuarded Y G φ).mapRel f =
      .existsGuarded Y ⟨G.n, f G.R, G.ts⟩ (φ.mapRel f) := by rfl

@[simp, grind =] theorem mapRel_bot (f : ∀ {n : ℕ}, L.Relations n → L'.Relations n) :
    (bot : GFFormula L Var).mapRel f = bot := by rfl

@[simp, grind =] theorem mapRel_or (f : ∀ {n : ℕ}, L.Relations n → L'.Relations n)
    (φ ψ : GFFormula L Var) : (φ.or ψ).mapRel f = (φ.mapRel f).or (ψ.mapRel f) := by rfl

@[simp, grind =] theorem mapRel_imp (f : ∀ {n : ℕ}, L.Relations n → L'.Relations n)
    (φ ψ : GFFormula L Var) : (φ.imp ψ).mapRel f = (φ.mapRel f).imp (ψ.mapRel f) := by rfl

@[simp, grind =] theorem mapRel_iff (f : ∀ {n : ℕ}, L.Relations n → L'.Relations n)
    (φ ψ : GFFormula L Var) : (φ.iff ψ).mapRel f = (φ.mapRel f).iff (ψ.mapRel f) := by rfl

@[simp, grind =] theorem mapRel_forallGuarded (f : ∀ {n : ℕ}, L.Relations n → L'.Relations n)
    (Y : Finset Var) (G : GFGuard L Var) (φ : GFFormula L Var) :
    (forallGuarded Y G φ).mapRel f =
      forallGuarded Y ⟨G.n, f G.R, G.ts⟩ (φ.mapRel f) := by rfl

/-- Relational signature lifting preserves satisfaction whenever relation interpretations agree
along `f`. -/
theorem realize_mapRel {M : Type z} [sL : L.Structure M] (sL' : L'.Structure M)
    (f : ∀ {n : ℕ}, L.Relations n → L'.Relations n)
    (hf : ∀ {n : ℕ} (R : L.Relations n) (d : Fin n → M),
      @Structure.RelMap L' M sL' n (f R) d ↔ @Structure.RelMap L M sL n R d)
    (g : Var → M) (φ : GFFormula L Var) :
    @GFFormula.Realize L' Var M sL' g (φ.mapRel f) ↔
      @GFFormula.Realize L Var M sL g φ := by
  let _ : L'.Structure M := sL'
  induction φ generalizing g with
  | top => rfl
  | rel R ts =>
    rw [mapRel_rel, realize_rel, realize_rel]
    exact hf R (g ∘ ts)
  | not φ ih =>
    rw [mapRel_not, realize_not, realize_not]
    exact not_congr (ih g)
  | and φ ψ ihφ ihψ =>
    rw [mapRel_and, realize_and, realize_and]
    exact and_congr (ihφ g) (ihψ g)
  | existsGuarded Y G φ ih =>
    rw [mapRel_existsGuarded, realize_existsGuarded, realize_existsGuarded]
    exact exists_congr fun g' ↦ and_congr_right fun _ ↦
      and_congr (by simp only [GFGuard.realize_mk]; exact hf G.R (g' ∘ G.ts)) (ih g')

@[simp, grind =] theorem freeVars_mapRel [DecidableEq Var]
    (f : ∀ {n : ℕ}, L.Relations n → L'.Relations n) (φ : GFFormula L Var) :
    (φ.mapRel f).freeVars = φ.freeVars := by
  induction φ with
  | top | rel _ _ => rfl
  | not φ ih => simp only [mapRel_not, freeVars_not, ih]
  | and φ ψ ihφ ihψ => simp only [mapRel_and, freeVars_and, ihφ, ihψ]
  | existsGuarded Y G φ ih =>
    simp only [mapRel_existsGuarded, freeVars_existsGuarded, GFGuard.vars_def, ih]

@[simp, grind =] theorem wellGuarded_mapRel [DecidableEq Var]
    (f : ∀ {n : ℕ}, L.Relations n → L'.Relations n) (φ : GFFormula L Var) :
    (φ.mapRel f).WellGuarded ↔ φ.WellGuarded := by
  induction φ with
  | top | rel _ _ => rfl
  | not φ ih => exact ih
  | and φ ψ ihφ ihψ => exact and_congr ihφ ihψ
  | existsGuarded Y G φ ih =>
    simp only [mapRel_existsGuarded, wellGuarded_existsGuarded, freeVars_mapRel, GFGuard.vars_def,
      ih]

@[simp, grind =] theorem maxGuardCard_mapRel [DecidableEq Var]
    (f : ∀ {n : ℕ}, L.Relations n → L'.Relations n) (φ : GFFormula L Var) :
    (φ.mapRel f).maxGuardCard = φ.maxGuardCard := by
  induction φ with
  | top | rel _ _ => rfl
  | not φ ih => exact ih
  | and φ ψ ihφ ihψ => simp only [mapRel_and, maxGuardCard_and, ihφ, ihψ]
  | existsGuarded Y G φ ih =>
    simp only [mapRel_existsGuarded, maxGuardCard_existsGuarded, GFGuard.vars_def, ih]

@[simp, grind =] theorem gfSize_mapRel
    (f : ∀ {n : ℕ}, L.Relations n → L'.Relations n) (φ : GFFormula L Var) :
    (φ.mapRel f).gfSize = φ.gfSize := by
  induction φ with
  | top | rel _ _ => rfl
  | not φ ih => simp only [mapRel_not, gfSize_not, ih]
  | and φ ψ ihφ ihψ => simp only [mapRel_and, gfSize_and, ihφ, ihψ]
  | existsGuarded Y G φ ih => simp only [mapRel_existsGuarded, gfSize_existsGuarded, ih]

@[simp, grind =] theorem gfQuantDepth_mapRel
    (f : ∀ {n : ℕ}, L.Relations n → L'.Relations n) (φ : GFFormula L Var) :
    (φ.mapRel f).gfQuantDepth = φ.gfQuantDepth := by
  induction φ with
  | top | rel _ _ => rfl
  | not φ ih => exact ih
  | and φ ψ ihφ ihψ => simp only [mapRel_and, gfQuantDepth_and, ihφ, ihψ]
  | existsGuarded Y G φ ih => simp only [mapRel_existsGuarded, gfQuantDepth_existsGuarded, ih]

end MapRel

section BigAnd

variable {L : Language.{u, v}} {Var : Type w'}

/-- Finite conjunction $\bigwedge_{\varphi \in l} \varphi$ of a list of $\mathrm{GF}$ formulas,
folding `.and` with base `.top`. -/
def gfBigAnd (l : List (GFFormula L Var)) : GFFormula L Var := l.foldr .and .top

theorem gfBigAnd_def (l : List (GFFormula L Var)) : gfBigAnd l = l.foldr .and .top := by rfl

@[simp, grind =] theorem gfBigAnd_nil : (gfBigAnd [] : GFFormula L Var) = .top := by rfl

@[simp, grind =] theorem gfBigAnd_cons (φ : GFFormula L Var) (l : List (GFFormula L Var)) :
    gfBigAnd (φ :: l) = .and φ (gfBigAnd l) := by rfl

@[simp, grind =] theorem realize_gfBigAnd {M : Type z} [L.Structure M] (g : Var → M)
    (l : List (GFFormula L Var)) :
    (gfBigAnd l).Realize g ↔ ∀ φ ∈ l, φ.Realize g := by
  induction l with
  | nil => simp
  | cons φ l ih => simp [ih]

@[simp, grind =] theorem wellGuarded_gfBigAnd [DecidableEq Var] (l : List (GFFormula L Var)) :
    (gfBigAnd l).WellGuarded ↔ ∀ φ ∈ l, φ.WellGuarded := by
  induction l with
  | nil => simp
  | cons φ l ih => simp [ih]

@[simp, grind =] theorem mem_freeVars_gfBigAnd [DecidableEq Var]
    (l : List (GFFormula L Var)) (x : Var) :
    x ∈ (gfBigAnd l).freeVars ↔ ∃ φ ∈ l, x ∈ φ.freeVars := by
  induction l with
  | nil => simp
  | cons φ l ih =>
    simp only [gfBigAnd_cons, freeVars_and, Finset.mem_union, ih, List.mem_cons]
    constructor
    · rintro (hx | ⟨ψ, hψ, hx⟩)
      · exact ⟨φ, Or.inl rfl, hx⟩
      · exact ⟨ψ, Or.inr hψ, hx⟩
    · rintro ⟨ψ, rfl | hψ, hx⟩
      · exact Or.inl hx
      · exact Or.inr ⟨ψ, hψ, hx⟩

theorem freeVars_gfBigAnd [DecidableEq Var] (l : List (GFFormula L Var)) :
    (gfBigAnd l).freeVars = l.foldr (fun φ acc ↦ φ.freeVars ∪ acc) ∅ := by
  induction l with
  | nil => rfl
  | cons φ l ih => simp only [gfBigAnd_cons, freeVars_and, ih, List.foldr_cons]

theorem freeVars_gfBigAnd_eq_empty [DecidableEq Var] {l : List (GFFormula L Var)}
    (hl : ∀ φ ∈ l, φ.freeVars = ∅) : (gfBigAnd l).freeVars = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨φ, hφ, hxφ⟩ := (mem_freeVars_gfBigAnd l x).mp hx
  rw [hl φ hφ] at hxφ
  exact Finset.notMem_empty x hxφ

@[simp, grind =] theorem gfQuantDepth_gfBigAnd (l : List (GFFormula L Var)) :
    (gfBigAnd l).gfQuantDepth = l.foldr (fun φ acc ↦ max φ.gfQuantDepth acc) 0 := by
  induction l with
  | nil => rfl
  | cons φ l ih => simp only [gfBigAnd_cons, gfQuantDepth_and, ih, List.foldr_cons]

theorem gfQuantDepth_gfBigAnd_le (l : List (GFFormula L Var)) (k : ℕ) :
    (gfBigAnd l).gfQuantDepth ≤ k ↔ ∀ φ ∈ l, φ.gfQuantDepth ≤ k := by
  induction l with
  | nil => simp
  | cons φ l ih =>
    simp only [gfBigAnd_cons, gfQuantDepth_and, Nat.max_le, ih, List.mem_cons, forall_eq_or_imp]

theorem maxGuardCard_gfBigAnd_le [DecidableEq Var] (l : List (GFFormula L Var)) (k : ℕ) :
    (gfBigAnd l).maxGuardCard ≤ k ↔ ∀ φ ∈ l, φ.maxGuardCard ≤ k := by
  induction l with
  | nil => simp
  | cons φ l ih => simp [ih]

@[simp, grind =] theorem gfSize_gfBigAnd (l : List (GFFormula L Var)) :
    (gfBigAnd l).gfSize = (l.map (fun φ ↦ φ.gfSize + 1)).sum + 1 := by
  induction l with
  | nil => simp
  | cons φ l ih =>
    simp only [gfBigAnd_cons, gfSize_and, ih, List.map_cons, List.sum_cons]
    omega

theorem gfSize_gfBigAnd_le (l : List (GFFormula L Var)) :
    (gfBigAnd l).gfSize ≤ (l.map (fun φ ↦ φ.gfSize + 1)).sum + 1 :=
  (gfSize_gfBigAnd l).le

end BigAnd

section ScottNormalForm

variable {L : Language.{u, v}} {Var : Type w'} [DecidableEq Var]

/-- Single recursive Tseitin flattening step `snfStep nextId φ`, returning a quantifier-free
surrogate formula over `snfLang L`, the list of Scott-normal-form defining clauses of quantifier
depth $\le 2$, and the next unused predicate identifier. -/
noncomputable def snfStep (nextId : ℕ) :
    GFFormula L Var → GFFormula (snfLang L) Var × List (GFFormula (snfLang L) Var) × ℕ
  | .top => (.top, [], nextId)
  | .rel R ts => (.rel (.inl R) ts, [], nextId)
  | .not φ =>
      let res := snfStep nextId φ
      (.not res.1, res.2.1, res.2.2)
  | .and φ ψ =>
      let res₁ := snfStep nextId φ
      let res₂ := snfStep res₁.2.2 ψ
      (.and res₁.1 res₂.1, res₁.2.1 ++ res₂.2.1, res₂.2.2)
  | .existsGuarded Y G θ =>
      let res := snfStep nextId θ
      let θ' := res.1
      let axθ := res.2.1
      let nid₁ := res.2.2
      let F : Finset Var := (G.vars ∪ θ.freeVars) \ Y
      let xs : List Var := F.toList
      let ts : Fin xs.length → Var := fun i ↦ xs[i]
      let Q : (snfLang L).Relations xs.length := .inr ⟨nid₁⟩
      let qGuard : GFGuard (snfLang L) Var := ⟨xs.length, Q, ts⟩
      let gLift : GFGuard (snfLang L) Var := ⟨G.n, .inl G.R, G.ts⟩
      let ax1 : GFFormula (snfLang L) Var :=
        forallGuarded F qGuard (.existsGuarded Y gLift θ')
      let ax2 : GFFormula (snfLang L) Var :=
        forallGuarded G.vars gLift (.imp θ' (.rel Q ts))
      (.rel Q ts, ax1 :: ax2 :: axθ, nid₁ + 1)

@[simp] theorem snfStep_top (nextId : ℕ) :
    (snfStep nextId (.top : GFFormula L Var)) = (.top, [], nextId) := by rfl

@[simp] theorem snfStep_rel (nextId : ℕ) {n : ℕ} (R : L.Relations n) (ts : Fin n → Var) :
    snfStep nextId (rel R ts) = (.rel (.inl R) ts, [], nextId) := by rfl

@[simp] theorem snfStep_not (nextId : ℕ) (φ : GFFormula L Var) :
    snfStep nextId (not φ) =
      let res := snfStep nextId φ
      (.not res.1, res.2.1, res.2.2) := by rfl

@[simp] theorem snfStep_and (nextId : ℕ) (φ ψ : GFFormula L Var) :
    snfStep nextId (and φ ψ) =
      let res₁ := snfStep nextId φ
      let res₂ := snfStep res₁.2.2 ψ
      (.and res₁.1 res₂.1, res₁.2.1 ++ res₂.2.1, res₂.2.2) := by rfl

theorem snfStep_existsGuarded (nextId : ℕ) (Y : Finset Var) (G : GFGuard L Var)
    (θ : GFFormula L Var) :
    snfStep nextId (existsGuarded Y G θ) =
      let res := snfStep nextId θ
      let θ' := res.1
      let axθ := res.2.1
      let nid₁ := res.2.2
      let F : Finset Var := (G.vars ∪ θ.freeVars) \ Y
      let xs : List Var := F.toList
      let ts : Fin xs.length → Var := fun i ↦ xs[i]
      let Q : (snfLang L).Relations xs.length := .inr ⟨nid₁⟩
      let qGuard : GFGuard (snfLang L) Var := ⟨xs.length, Q, ts⟩
      let gLift : GFGuard (snfLang L) Var := ⟨G.n, .inl G.R, G.ts⟩
      let ax1 : GFFormula (snfLang L) Var :=
        forallGuarded F qGuard (.existsGuarded Y gLift θ')
      let ax2 : GFFormula (snfLang L) Var :=
        forallGuarded G.vars gLift (.imp θ' (.rel Q ts))
      (.rel Q ts, ax1 :: ax2 :: axθ, nid₁ + 1) := by rfl

/-- Constructive, variable-preserving Scott normal form translation
`toScottNormalForm : GFFormula L Var → GFFormula (snfLang L) Var` via Tseitin flattening. -/
noncomputable def toScottNormalForm (φ : GFFormula L Var) : GFFormula (snfLang L) Var :=
  let res := snfStep 0 φ
  .and res.1 (gfBigAnd res.2.1)

theorem toScottNormalForm_def (φ : GFFormula L Var) :
    toScottNormalForm φ =
      let res := snfStep 0 φ
      .and res.1 (gfBigAnd res.2.1) := by rfl

private lemma freeVars_snfList (F : Finset Var) :
    Finset.univ.image (fun i : Fin F.toList.length ↦ F.toList[i]) = F := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact Finset.mem_toList.mp (List.getElem_mem ..)
  · intro hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hx)
    exact ⟨⟨i, hi⟩, rfl⟩

private lemma snfStep_id_le (nid : ℕ) (φ : GFFormula L Var) :
    nid ≤ (snfStep nid φ).2.2 := by
  induction φ generalizing nid with
  | top | rel _ _ => simp
  | not φ ih => simpa using ih nid
  | and φ ψ ihφ ihψ =>
    simp only [snfStep_and]
    exact (ihφ nid).trans (ihψ (snfStep nid φ).2.2)
  | existsGuarded Y G θ ih =>
    rw [snfStep_existsGuarded]
    exact (ih nid).trans (Nat.le_succ _)

private lemma snfStep_gfQuantDepth_fst (nid : ℕ) (φ : GFFormula L Var) :
    (snfStep nid φ).1.gfQuantDepth = 0 := by
  induction φ generalizing nid with
  | top => rfl
  | rel _ _ => simp only [snfStep_rel, gfQuantDepth_rel]
  | not φ ih => simp [ih nid]
  | and φ ψ ihφ ihψ => simp [ihφ nid, ihψ (snfStep nid φ).2.2]
  | existsGuarded Y G θ _ =>
    rw [snfStep_existsGuarded]
    exact gfQuantDepth_rel _ _

private lemma snfStep_gfQuantDepth_snd (nid : ℕ) (φ : GFFormula L Var) :
    ∀ a ∈ (snfStep nid φ).2.1, a.gfQuantDepth ≤ 2 := by
  induction φ generalizing nid with
  | top | rel _ _ => simp
  | not φ ih => simpa using ih nid
  | and φ ψ ihφ ihψ =>
    simp only [snfStep_and, List.mem_append]
    rintro a (ha | ha)
    · exact ihφ nid a ha
    · exact ihψ (snfStep nid φ).2.2 a ha
  | existsGuarded Y G θ ih =>
    rw [snfStep_existsGuarded]
    simp only [List.mem_cons]
    rintro a (rfl | rfl | ha)
    · simp only [gfQuantDepth_forallGuarded, gfQuantDepth_existsGuarded,
        snfStep_gfQuantDepth_fst nid θ]
      omega
    · simp only [gfQuantDepth_forallGuarded, gfQuantDepth_imp, gfQuantDepth_rel,
        snfStep_gfQuantDepth_fst nid θ, max_self]
      omega
    · exact ih nid a ha

private lemma snfStep_freeVars_fst (nid : ℕ) (φ : GFFormula L Var) :
    (snfStep nid φ).1.freeVars = φ.freeVars := by
  induction φ generalizing nid with
  | top => rfl
  | rel _ _ => simp only [snfStep_rel, freeVars_rel]
  | not φ ih => simp [ih nid]
  | and φ ψ ihφ ihψ => simp [ihφ nid, ihψ (snfStep nid φ).2.2]
  | existsGuarded Y G θ _ =>
    rw [snfStep_existsGuarded]
    simp only [freeVars_rel, freeVars_existsGuarded]
    exact freeVars_snfList ((G.vars ∪ θ.freeVars) \ Y)

private lemma snfStep_maxGuardCard_fst (nid : ℕ) (φ : GFFormula L Var) :
    (snfStep nid φ).1.maxGuardCard = 0 := by
  induction φ generalizing nid with
  | top => rfl
  | rel _ _ => simp only [snfStep_rel, maxGuardCard_rel]
  | not φ ih => simp only [snfStep_not, maxGuardCard_not, ih nid]
  | and φ ψ ihφ ihψ =>
    simp only [snfStep_and, maxGuardCard_and, ihφ nid, ihψ (snfStep nid φ).2.2, max_self]
  | existsGuarded _ _ _ _ =>
    rw [snfStep_existsGuarded]
    exact maxGuardCard_rel _ _

private lemma snfStep_wellGuarded_and_closed (nid : ℕ) {φ : GFFormula L Var}
    (hφ : φ.WellGuarded) :
    (snfStep nid φ).1.WellGuarded ∧
      ∀ a ∈ (snfStep nid φ).2.1, a.WellGuarded ∧ a.freeVars = ∅ := by
  induction φ generalizing nid with
  | top => simp
  | rel _ _ =>
    simp only [snfStep_rel, wellGuarded_rel, List.not_mem_nil, false_implies, implies_true,
      and_self]
  | not φ ih => simpa using ih nid hφ
  | and φ ψ ihφ ihψ =>
    rcases ihφ nid hφ.1 with ⟨h1, ha1⟩
    rcases ihψ (snfStep nid φ).2.2 hφ.2 with ⟨h2, ha2⟩
    refine ⟨⟨h1, h2⟩, ?_⟩
    simp only [snfStep_and, List.mem_append]
    rintro a (ha | ha)
    · exact ha1 a ha
    · exact ha2 a ha
  | existsGuarded Y G θ ih =>
    rcases hφ with ⟨hθ_sub, hY_sub, hθ_wg⟩
    rcases ih nid hθ_wg with ⟨hθ'_wg, haθ⟩
    have hθ'_fv : (snfStep nid θ).1.freeVars = θ.freeVars := snfStep_freeVars_fst nid θ
    let F : Finset Var := (G.vars ∪ θ.freeVars) \ Y
    have hF_sub : F ⊆ G.vars := fun z hz ↦
      (Finset.mem_union.mp (Finset.mem_sdiff.mp hz).1).elim id fun h ↦ hθ_sub h
    have hqVars : (GFGuard.mk F.toList.length (.inr ⟨(snfStep nid θ).2.2⟩)
        (fun i : Fin F.toList.length ↦ F.toList[i]) : GFGuard (snfLang L) Var).vars = F := by
      simpa [GFGuard.vars_def] using freeVars_snfList F
    have hgVars : (GFGuard.mk G.n (.inl G.R) G.ts : GFGuard (snfLang L) Var).vars = G.vars :=
      rfl
    rw [snfStep_existsGuarded]
    refine ⟨wellGuarded_rel _ _, ?_⟩
    simp only [List.mem_cons]
    rintro a (rfl | rfl | ha)
    · refine ⟨?_, ?_⟩
      · simp only [wellGuarded_forallGuarded, freeVars_existsGuarded, wellGuarded_existsGuarded,
          hgVars, hθ'_fv]
        rw [hqVars]
        exact ⟨Finset.Subset.rfl, Finset.Subset.rfl, hθ_sub, hY_sub, hθ'_wg⟩
      · simp only [freeVars_forallGuarded, freeVars_existsGuarded, hgVars, hθ'_fv]
        rw [hqVars]
        change (F ∪ F) \ F = ∅
        rw [Finset.union_self, Finset.sdiff_self]
    · refine ⟨?_, ?_⟩
      · simp only [wellGuarded_forallGuarded, freeVars_imp, freeVars_rel, wellGuarded_imp,
          wellGuarded_rel, and_true, hgVars, hθ'_fv]
        rw [freeVars_snfList]
        exact ⟨Finset.union_subset hθ_sub hF_sub, Finset.Subset.rfl, hθ'_wg⟩
      · simp only [freeVars_forallGuarded, freeVars_imp, freeVars_rel, hgVars, hθ'_fv]
        rw [freeVars_snfList, Finset.sdiff_eq_empty_iff_subset]
        exact Finset.union_subset Finset.Subset.rfl (Finset.union_subset hθ_sub hF_sub)
    · exact haθ a ha

private lemma snfStep_maxGuardCard (nid : ℕ) {φ : GFFormula L Var} (hφ : φ.WellGuarded) :
    (snfStep nid φ).1.maxGuardCard ≤ φ.maxGuardCard ∧
      ∀ a ∈ (snfStep nid φ).2.1, a.maxGuardCard ≤ φ.maxGuardCard := by
  induction φ generalizing nid with
  | top => simp
  | rel _ _ =>
    simp only [snfStep_rel, maxGuardCard_rel, List.not_mem_nil, false_implies, implies_true,
      and_true, Nat.zero_le]
  | not φ ih => simpa using ih nid hφ
  | and φ ψ ihφ ihψ =>
    rcases ihφ nid hφ.1 with ⟨h1, ha1⟩
    rcases ihψ (snfStep nid φ).2.2 hφ.2 with ⟨h2, ha2⟩
    refine ⟨max_le_max h1 h2, ?_⟩
    simp only [snfStep_and, List.mem_append, maxGuardCard_and]
    rintro a (ha | ha)
    · exact (ha1 a ha).trans (le_max_left _ _)
    · exact (ha2 a ha).trans (le_max_right _ _)
  | existsGuarded Y G θ ih =>
    rcases hφ with ⟨hθ_sub, _, hθ_wg⟩
    rcases ih nid hθ_wg with ⟨_, haθ⟩
    let F : Finset Var := (G.vars ∪ θ.freeVars) \ Y
    have hF_sub : F ⊆ G.vars := fun z hz ↦
      (Finset.mem_union.mp (Finset.mem_sdiff.mp hz).1).elim id fun h ↦ hθ_sub h
    have hF_card : F.card ≤ G.vars.card := Finset.card_le_card hF_sub
    have hqVars : (GFGuard.mk F.toList.length (.inr ⟨(snfStep nid θ).2.2⟩)
        (fun i : Fin F.toList.length ↦ F.toList[i]) : GFGuard (snfLang L) Var).vars = F := by
      simpa [GFGuard.vars_def] using freeVars_snfList F
    have hgVars : (GFGuard.mk G.n (.inl G.R) G.ts : GFGuard (snfLang L) Var).vars = G.vars :=
      rfl
    have hθ'_zero : (snfStep nid θ).1.maxGuardCard = 0 := snfStep_maxGuardCard_fst nid θ
    rw [snfStep_existsGuarded]
    refine ⟨by simp only [maxGuardCard_rel, Nat.zero_le], ?_⟩
    simp only [List.mem_cons, maxGuardCard_existsGuarded]
    rintro a (rfl | rfl | ha)
    · simp only [maxGuardCard_forallGuarded, maxGuardCard_existsGuarded, hgVars, hθ'_zero]
      rw [hqVars]
      exact max_le (hF_card.trans (le_max_left _ _))
        (max_le (le_max_left _ _) (Nat.zero_le _))
    · simp only [maxGuardCard_forallGuarded, maxGuardCard_imp, maxGuardCard_rel, hgVars,
        hθ'_zero, max_self]
      exact max_le (le_max_left _ _) (Nat.zero_le _)
    · exact (haθ a ha).trans (le_max_right _ _)

private lemma snfStep_size_invariant (nid : ℕ) (φ : GFFormula L Var) :
    2 * (snfStep nid φ).1.gfSize +
      ((snfStep nid φ).2.1.map (fun a ↦ a.gfSize + 1)).sum + 7 ≤ 9 * φ.gfSize := by
  induction φ generalizing nid with
  | top => simp
  | rel _ _ => simp only [snfStep_rel, gfSize_rel, List.map_nil, List.sum_nil]; decide
  | not φ ih =>
    have h := ih nid
    simp only [snfStep_not, gfSize_not]
    omega
  | and φ ψ ihφ ihψ =>
    have h1 := ihφ nid
    have h2 := ihψ (snfStep nid φ).2.2
    simp only [snfStep_and, gfSize_and, List.map_append, List.sum_append]
    omega
  | existsGuarded Y G θ ih =>
    have h := ih nid
    rw [snfStep_existsGuarded]
    simp only [List.map_cons, List.sum_cons, gfSize_forallGuarded, gfSize_existsGuarded, gfSize_imp,
      gfSize_rel]
    omega

/-- The Scott normal form translation `toScottNormalForm φ` preserves well-guardedness. -/
theorem wellGuarded_toScottNormalForm {φ : GFFormula L Var} (hφ : φ.WellGuarded) :
    (toScottNormalForm φ).WellGuarded := by
  rcases snfStep_wellGuarded_and_closed 0 hφ with ⟨hFst, hSnd⟩
  rw [toScottNormalForm_def]
  exact ⟨hFst, (wellGuarded_gfBigAnd _).mpr fun a ha ↦ (hSnd a ha).1⟩

/-- Every translated formula `toScottNormalForm φ` is in Scott normal form (`gfQuantDepth ≤ 2`). -/
theorem isScottNormalForm_toScottNormalForm (φ : GFFormula L Var) :
    (toScottNormalForm φ).IsScottNormalForm := by
  rw [isScottNormalForm_iff, toScottNormalForm_def, gfQuantDepth_and,
    snfStep_gfQuantDepth_fst 0 φ, Nat.max_eq_right (Nat.zero_le _), gfQuantDepth_gfBigAnd_le]
  exact snfStep_gfQuantDepth_snd 0 φ

/-- For any well-guarded formula $\varphi$, the free variables of `toScottNormalForm φ` coincide
with those of $\varphi$. -/
theorem freeVars_toScottNormalForm {φ : GFFormula L Var} (hφ : φ.WellGuarded) :
    (toScottNormalForm φ).freeVars = φ.freeVars := by
  rcases snfStep_wellGuarded_and_closed 0 hφ with ⟨_, hSnd⟩
  rw [toScottNormalForm_def, freeVars_and, snfStep_freeVars_fst 0 φ,
    freeVars_gfBigAnd_eq_empty fun a ha ↦ (hSnd a ha).2, Finset.union_empty]

/-- For any well-guarded formula $\varphi$, `freeVars (toScottNormalForm φ) ⊆ freeVars φ`. -/
theorem freeVars_toScottNormalForm_subset {φ : GFFormula L Var} (hφ : φ.WellGuarded) :
    (toScottNormalForm φ).freeVars ⊆ φ.freeVars := by
  rw [freeVars_toScottNormalForm hφ]

/-- For any well-guarded formula $\varphi$, the Tseitin normal-form translation does not increase
the maximum guard width `maxGuardCard`. -/
theorem maxGuardCard_toScottNormalForm_le {φ : GFFormula L Var} (hφ : φ.WellGuarded) :
    (toScottNormalForm φ).maxGuardCard ≤ φ.maxGuardCard := by
  rcases snfStep_maxGuardCard 0 hφ with ⟨hFst, hSnd⟩
  rw [toScottNormalForm_def, maxGuardCard_and]
  exact max_le hFst ((maxGuardCard_gfBigAnd_le _ _).mpr hSnd)

/-- Linear size bound for the Scott normal form translation:
`gfSize (toScottNormalForm φ) ≤ 9 * gfSize φ` (hence also `≤ 10 * gfSize φ + 1`). -/
theorem gfSize_toScottNormalForm_le (φ : GFFormula L Var) :
    (toScottNormalForm φ).gfSize ≤ 9 * φ.gfSize := by
  have hInv := snfStep_size_invariant 0 φ
  have hPos := (snfStep 0 φ).1.gfSize_pos
  rw [toScottNormalForm_def, gfSize_and, gfSize_gfBigAnd]
  omega

@[instance_reducible]
private def restrictSnfStructure {M : Type z} (sSnf : (snfLang L).Structure M) :
    L.Structure M where
  funMap := @Structure.funMap (snfLang L) M sSnf
  RelMap R d := @Structure.RelMap (snfLang L) M sSnf _ (.inl R) d

private lemma snfStep_sound_aux {M : Type z} (sSnf : (snfLang L).Structure M) (nid : ℕ)
    {φ : GFFormula L Var} (hφ : φ.WellGuarded)
    (hAxs : ∀ a ∈ (snfStep nid φ).2.1, ∀ h : Var → M,
      @GFFormula.Realize (snfLang L) Var M sSnf h a) :
    ∀ h : Var → M,
      @GFFormula.Realize (snfLang L) Var M sSnf h (snfStep nid φ).1 ↔
        @GFFormula.Realize L Var M (restrictSnfStructure sSnf) h φ := by
  let _ : L.Structure M := restrictSnfStructure sSnf
  induction φ generalizing nid with
  | top => intro _; rfl
  | rel R ts => intro _; rfl
  | not φ ih =>
    intro h
    simpa [snfStep_not] using not_congr (ih nid hφ hAxs h)
  | and φ ψ ihφ ihψ =>
    intro h
    have hAxs₁ : ∀ a ∈ (snfStep nid φ).2.1, ∀ h : Var → M,
        @GFFormula.Realize (snfLang L) Var M sSnf h a := fun a ha ↦
      hAxs a (by simp [snfStep_and, ha])
    have hAxs₂ : ∀ a ∈ (snfStep (snfStep nid φ).2.2 ψ).2.1, ∀ h : Var → M,
        @GFFormula.Realize (snfLang L) Var M sSnf h a := fun a ha ↦
      hAxs a (by simp [snfStep_and, ha])
    simpa [snfStep_and] using
      and_congr (ihφ nid hφ.1 hAxs₁ h) (ihψ (snfStep nid φ).2.2 hφ.2 hAxs₂ h)
  | existsGuarded Y G θ ih =>
    rcases hφ with ⟨_, _, hθ_wg⟩
    let res := snfStep nid θ
    let F : Finset Var := (G.vars ∪ θ.freeVars) \ Y
    let xs : List Var := F.toList
    let ts : Fin xs.length → Var := fun i ↦ xs[i]
    let Q : (snfLang L).Relations xs.length := .inr ⟨res.2.2⟩
    let qGuard : GFGuard (snfLang L) Var := ⟨xs.length, Q, ts⟩
    let gLift : GFGuard (snfLang L) Var := ⟨G.n, .inl G.R, G.ts⟩
    have hAx1 : ∀ h : Var → M,
        @GFFormula.Realize (snfLang L) Var M sSnf h
          (forallGuarded F qGuard (.existsGuarded Y gLift res.1)) :=
      hAxs _ (by rw [snfStep_existsGuarded]; exact List.mem_cons_self)
    have hAx2 : ∀ h : Var → M,
        @GFFormula.Realize (snfLang L) Var M sSnf h
          (forallGuarded G.vars gLift (.imp res.1 (.rel Q ts))) :=
      hAxs _ (by rw [snfStep_existsGuarded]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    have hAxθ : ∀ a ∈ res.2.1, ∀ h : Var → M,
        @GFFormula.Realize (snfLang L) Var M sSnf h a := fun a ha ↦
      hAxs a (by
        rw [snfStep_existsGuarded]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha))
    have ihθ := ih nid hθ_wg hAxθ
    intro h
    rw [snfStep_existsGuarded]
    dsimp only
    change @GFFormula.Realize (snfLang L) Var M sSnf h (.rel Q ts) ↔
      @GFFormula.Realize L Var M (restrictSnfStructure sSnf) h (.existsGuarded Y G θ)
    constructor
    · intro hRel
      have h1 := (@realize_forallGuarded (snfLang L) Var M sSnf h F qGuard
        (.existsGuarded Y gLift res.1)).mp (hAx1 h) h (fun _ _ ↦ rfl) hRel
      rw [@realize_existsGuarded (snfLang L) Var M sSnf h Y gLift res.1] at h1
      rcases h1 with ⟨h', hh', hG', hθ'⟩
      rw [@realize_existsGuarded L Var M (restrictSnfStructure sSnf) h Y G θ]
      exact ⟨h', hh', hG', (ihθ h').mp hθ'⟩
    · intro hEx
      rw [@realize_existsGuarded L Var M (restrictSnfStructure sSnf) h Y G θ] at hEx
      rcases hEx with ⟨h', hh', hG', hθ'⟩
      have hImp := (@realize_forallGuarded (snfLang L) Var M sSnf h' G.vars gLift
        (.imp res.1 (.rel Q ts))).mp (hAx2 h') h' (fun _ _ ↦ rfl) hG'
      rw [@realize_imp (snfLang L) Var M sSnf h' res.1 (.rel Q ts)] at hImp
      have hRel' : @GFFormula.Realize (snfLang L) Var M sSnf h' (.rel Q ts) :=
        hImp ((ihθ h').mpr hθ')
      have hAgree : AgreeOn (.rel Q ts : GFFormula (snfLang L) Var).freeVars h h' := by
        intro z hz
        rw [freeVars_rel, freeVars_snfList] at hz
        exact (hh' z (Finset.mem_sdiff.mp hz).2).symm
      let _ : (snfLang L).Structure M := sSnf
      exact (realize_congr hAgree).mpr hRel'

private def snfInterp {M : Type z} [L.Structure M] (nid : ℕ) :
    GFFormula L Var → ℕ → ∀ (m : ℕ), (Fin m → M) → Prop
  | .top, _, _, _ => False
  | .rel _ _, _, _, _ => False
  | .not φ, k, m, d => snfInterp nid φ k m d
  | .and φ ψ, k, m, d =>
      let nid₁ := (snfStep nid φ).2.2
      if k < nid₁ then snfInterp nid φ k m d else snfInterp nid₁ ψ k m d
  | .existsGuarded Y G θ, k, m, d =>
      let nid₁ := (snfStep nid θ).2.2
      if k = nid₁ then
        let F : Finset Var := (G.vars ∪ θ.freeVars) \ Y
        let xs : List Var := F.toList
        let ts : Fin xs.length → Var := fun i ↦ xs[i]
        if hm : m = xs.length then
          ∃ h : Var → M,
            (∀ i : Fin xs.length, h (ts i) = d (Fin.cast hm.symm i)) ∧
              (@GFFormula.Realize L Var M _ h (.existsGuarded Y G θ))
        else False
      else snfInterp nid θ k m d

@[instance_reducible]
private def snfStructure (M : Type z) [L.Structure M] (φ : GFFormula L Var) :
    (snfLang L).Structure M where
  funMap := @Structure.funMap L M _
  RelMap {m} R d := match R with
    | .inl R₀ => Structure.RelMap R₀ d
    | .inr ⟨k⟩ => snfInterp 0 φ k m d

private structure SnfAgree {M : Type z} [L.Structure M] (nid : ℕ) (ψ : GFFormula L Var)
    (sSnf : (snfLang L).Structure M) : Prop where
  base : ∀ {n : ℕ} (R : L.Relations n) (d : Fin n → M),
    @Structure.RelMap (snfLang L) M sSnf n (.inl R) d ↔ @Structure.RelMap L M _ n R d
  fresh : ∀ (k m : ℕ) (d : Fin m → M), nid ≤ k → k < (snfStep nid ψ).2.2 →
    (@Structure.RelMap (snfLang L) M sSnf m (.inr ⟨k⟩) d ↔ snfInterp nid ψ k m d)

private lemma snfAgree_snfStructure {M : Type z} [L.Structure M] (φ : GFFormula L Var) :
    SnfAgree 0 φ (snfStructure M φ) :=
  ⟨fun _ _ ↦ Iff.rfl, fun _ _ _ _ _ ↦ Iff.rfl⟩

private lemma snfStep_complete_aux {M : Type z} [L.Structure M]
    (sSnf : (snfLang L).Structure M) (nid : ℕ) (ψ : GFFormula L Var)
    (hAgree : SnfAgree nid ψ sSnf) :
    (∀ h : Var → M,
      @GFFormula.Realize (snfLang L) Var M sSnf h (snfStep nid ψ).1 ↔
        @GFFormula.Realize L Var M _ h ψ) ∧
      (∀ a ∈ (snfStep nid ψ).2.1, ∀ h : Var → M,
        @GFFormula.Realize (snfLang L) Var M sSnf h a) := by
  induction ψ generalizing nid with
  | top => exact ⟨fun _ ↦ Iff.rfl, fun _ ha ↦ False.elim (List.not_mem_nil ha)⟩
  | rel R ts =>
    refine ⟨fun h ↦ hAgree.base R (h ∘ ts), fun _ ha ↦ False.elim (List.not_mem_nil ha)⟩
  | not ψ ih =>
    have hAgree' : SnfAgree nid ψ sSnf := ⟨hAgree.base, hAgree.fresh⟩
    rcases ih nid hAgree' with ⟨ihR, ihA⟩
    exact ⟨fun h ↦ not_congr (ihR h), ihA⟩
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    let nid₁ := (snfStep nid ψ₁).2.2
    have hLe₁ : nid ≤ nid₁ := snfStep_id_le nid ψ₁
    have hLe₂ : nid₁ ≤ (snfStep nid₁ ψ₂).2.2 := snfStep_id_le nid₁ ψ₂
    have hAgree₁ : SnfAgree nid ψ₁ sSnf := ⟨hAgree.base, fun k m d hk₁ hk₂ ↦ by
      have hIff := hAgree.fresh k m d hk₁ (hk₂.trans_le hLe₂)
      simpa [snfInterp, nid₁, hk₂] using hIff⟩
    have hAgree₂ : SnfAgree nid₁ ψ₂ sSnf := ⟨hAgree.base, fun k m d hk₁ hk₂ ↦ by
      have hIff := hAgree.fresh k m d (hLe₁.trans hk₁) hk₂
      have hNotLt : ¬ k < nid₁ := Nat.not_lt.mpr hk₁
      simpa [snfInterp, nid₁, hNotLt] using hIff⟩
    rcases ih₁ nid hAgree₁ with ⟨ihR₁, ihA₁⟩
    rcases ih₂ nid₁ hAgree₂ with ⟨ihR₂, ihA₂⟩
    refine ⟨fun h ↦ and_congr (ihR₁ h) (ihR₂ h), fun a ha h ↦ ?_⟩
    simp only [snfStep_and, List.mem_append] at ha
    rcases ha with ha | ha
    · exact ihA₁ a ha h
    · exact ihA₂ a ha h
  | existsGuarded Y G θ ih =>
    let nid₁ := (snfStep nid θ).2.2
    have hLe₁ : nid ≤ nid₁ := snfStep_id_le nid θ
    have hAgreeθ : SnfAgree nid θ sSnf := ⟨hAgree.base, fun k m d hk₁ hk₂ ↦ by
      have hIff := hAgree.fresh k m d hk₁ (by
        rw [snfStep_existsGuarded]
        exact hk₂.trans (Nat.lt_succ_self nid₁))
      have hNe : k ≠ nid₁ := Nat.ne_of_lt hk₂
      simpa [snfInterp, nid₁, hNe] using hIff⟩
    rcases ih nid hAgreeθ with ⟨ihRθ, ihAθ⟩
    let res := snfStep nid θ
    let F : Finset Var := (G.vars ∪ θ.freeVars) \ Y
    let xs : List Var := F.toList
    let ts : Fin xs.length → Var := fun i ↦ xs[i]
    let Q : (snfLang L).Relations xs.length := .inr ⟨nid₁⟩
    let qGuard : GFGuard (snfLang L) Var := ⟨xs.length, Q, ts⟩
    let gLift : GFGuard (snfLang L) Var := ⟨G.n, .inl G.R, G.ts⟩
    have hQ : ∀ h : Var → M,
        @Structure.RelMap (snfLang L) M sSnf xs.length Q (h ∘ ts) ↔
          @GFFormula.Realize L Var M _ h (.existsGuarded Y G θ) := by
      intro h
      have hFresh := hAgree.fresh nid₁ xs.length (h ∘ ts) hLe₁ (by
        rw [snfStep_existsGuarded]; exact Nat.lt_succ_self nid₁)
      have hInterp : snfInterp nid (.existsGuarded Y G θ) nid₁ xs.length (h ∘ ts) ↔
          @GFFormula.Realize L Var M _ h (.existsGuarded Y G θ) := by
        dsimp only [snfInterp]
        split_ifs with hEq hm
        · constructor
          · rintro ⟨h', hh', hEx'⟩
            have hAgreeFV : AgreeOn (existsGuarded Y G θ).freeVars h' h := by
              intro z hz
              rw [freeVars_existsGuarded] at hz
              change z ∈ F at hz
              rw [← freeVars_snfList F] at hz
              rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
              simpa [ts] using hh' (Fin.cast hm i)
            exact (realize_congr hAgreeFV).mp hEx'
          · intro hEx
            exact ⟨h, fun _ ↦ rfl, hEx⟩
        · exact absurd rfl hm
        · exact absurd rfl hEq
      exact hFresh.trans hInterp
    rw [snfStep_existsGuarded]
    refine ⟨hQ, ?_⟩
    simp only [List.mem_cons]
    rintro a (rfl | rfl | ha) h
    · rw [@realize_forallGuarded (snfLang L) Var M sSnf h F qGuard (.existsGuarded Y gLift res.1)]
      intro g₁ _ hq
      have hEx := (hQ g₁).mp hq
      rw [realize_existsGuarded] at hEx
      rcases hEx with ⟨g₂, hg₂, hG, hθ⟩
      rw [@realize_existsGuarded (snfLang L) Var M sSnf g₁ Y gLift res.1]
      exact ⟨g₂, hg₂, (hAgree.base G.R (g₂ ∘ G.ts)).mpr hG, (ihRθ g₂).mpr hθ⟩
    · rw [@realize_forallGuarded (snfLang L) Var M sSnf h G.vars gLift (.imp res.1 (.rel Q ts))]
      intro g₁ _ hgL
      rw [@realize_imp (snfLang L) Var M sSnf g₁ res.1 (.rel Q ts)]
      intro hθ'
      have hG : G.Realize g₁ := (hAgree.base G.R (g₁ ∘ G.ts)).mp hgL
      have hθ : θ.Realize g₁ := (ihRθ g₁).mp hθ'
      exact (hQ g₁).mpr ⟨g₁, fun _ _ ↦ rfl, hG, hθ⟩
    · exact ihAθ a ha h

/-- **Equisatisfiability of Scott Normal Form**: a well-guarded $\mathrm{GF}$ formula $\varphi$
is satisfiable on standard $L$-structures if and only if `toScottNormalForm φ` is satisfiable on
standard `snfLang L`-structures. -/
theorem isSatisfiable_iff_toScottNormalForm_isSatisfiable {φ : GFFormula L Var}
    (hφ : φ.WellGuarded) :
    φ.IsSatisfiable ↔ (toScottNormalForm φ).IsSatisfiable := by
  constructor
  · rintro ⟨M, _, _, g, hg⟩
    let sSnf : (snfLang L).Structure M := snfStructure M φ
    obtain ⟨hMain, hAxs⟩ := snfStep_complete_aux sSnf 0 φ (snfAgree_snfStructure φ)
    refine ⟨M, sSnf, ‹_›, g, ?_⟩
    rw [toScottNormalForm_def, @realize_and (snfLang L) Var M sSnf]
    refine ⟨(hMain g).mpr hg, (@realize_gfBigAnd (snfLang L) Var M sSnf g _).mpr ?_⟩
    intro a ha
    exact hAxs a ha g
  · rintro ⟨M, sSnf, _, g, hg⟩
    rw [toScottNormalForm_def, @realize_and (snfLang L) Var M sSnf] at hg
    rcases hg with ⟨hMain, hBig⟩
    have hBig' : ∀ a ∈ (snfStep 0 φ).2.1, @GFFormula.Realize (snfLang L) Var M sSnf g a :=
      (@realize_gfBigAnd (snfLang L) Var M sSnf g _).mp hBig
    have hClosed := (snfStep_wellGuarded_and_closed 0 hφ).2
    have hAxs : ∀ a ∈ (snfStep 0 φ).2.1, ∀ h : Var → M,
        @GFFormula.Realize (snfLang L) Var M sSnf h a := by
      intro a ha h
      have hAgree : AgreeOn a.freeVars g h := by
        intro z hz
        rw [(hClosed a ha).2] at hz
        exact False.elim (Finset.notMem_empty z hz)
      let _ : (snfLang L).Structure M := sSnf
      exact (realize_congr hAgree).mp (hBig' a ha)
    exact ⟨M, restrictSnfStructure sSnf, ‹_›, g,
      (snfStep_sound_aux sSnf 0 hφ hAxs g).mp hMain⟩

end ScottNormalForm

section Witness

private def witnessDepthThreeFormula {L : Language.{u, v}} (R : L.Relations 2) :
    GFFormula L (Fin 4) :=
  let g1 : GFGuard L (Fin 4) := ⟨2, R, fun i ↦ if i = 0 then 0 else 1⟩
  let g2 : GFGuard L (Fin 4) := ⟨2, R, fun i ↦ if i = 0 then 1 else 2⟩
  let g3 : GFGuard L (Fin 4) := ⟨2, R, fun i ↦ if i = 0 then 2 else 3⟩
  let atom23 : GFFormula L (Fin 4) := .rel R (fun i ↦ if i = 0 then 2 else 3)
  .existsGuarded {0, 1} g1 (.existsGuarded {2} g2 (.existsGuarded {3} g3 atom23))

@[instance_reducible]
private def witnessFin4Structure (L : Language.{u, v}) : L.Structure (Fin 4) where
  funMap _ _ := 0
  RelMap {n} _ d := match n with
    | 2 => d 0 < d 1
    | _ => False

private lemma witness_fin4_subsets :
    let v01 : Finset (Fin 4) := Finset.univ.image (fun i : Fin 2 ↦ if i = 0 then 0 else 1)
    let v12 : Finset (Fin 4) := Finset.univ.image (fun i : Fin 2 ↦ if i = 0 then 1 else 2)
    let v23 : Finset (Fin 4) := Finset.univ.image (fun i : Fin 2 ↦ if i = 0 then 2 else 3)
    ((v12 ∪ (v23 ∪ v23) \ {3}) \ {2} ⊆ v01) ∧
    ({0, 1} ⊆ v01) ∧
    ((v23 ∪ v23) \ {3} ⊆ v12) ∧
    ({2} ⊆ v12) ∧
    (v23 ⊆ v23) ∧
    ({3} ⊆ v23) := by
  decide

/-- **Non-vacuity witness for Scott normal form**: over any first-order language $L$ containing a
binary relation symbol $R \in L.\mathrm{Relations}\ 2$, there exists a well-guarded $\mathrm{GF}$
formula $\varphi$ over `Fin 4` of quantifier depth $3$ (hence not in Scott normal form) such that
`toScottNormalForm φ` is well-guarded, lies in Scott normal form (`gfQuantDepth ≤ 2`), and both
$\varphi$ and `toScottNormalForm φ` are satisfiable. -/
theorem exists_scottNormalForm_witness_depth_three {L : Language.{u, v}} (R : L.Relations 2) :
    ∃ φ : GFFormula L (Fin 4),
      φ.WellGuarded ∧
      φ.gfQuantDepth = 3 ∧
      ¬ φ.IsScottNormalForm ∧
      (toScottNormalForm φ).WellGuarded ∧
      (toScottNormalForm φ).IsScottNormalForm ∧
      φ.IsSatisfiable ∧
      (toScottNormalForm φ).IsSatisfiable := by
  let φ := witnessDepthThreeFormula R
  have hWG : φ.WellGuarded := by
    simp only [φ, witnessDepthThreeFormula, wellGuarded_existsGuarded, wellGuarded_rel,
      freeVars_existsGuarded, freeVars_rel, GFGuard.vars_def, and_true]
    exact witness_fin4_subsets
  have hDepth : φ.gfQuantDepth = 3 := by
    simp only [φ, witnessDepthThreeFormula, gfQuantDepth_existsGuarded, gfQuantDepth_rel]
  have hNotSNF : ¬ φ.IsScottNormalForm := by
    rw [isScottNormalForm_iff, hDepth]
    omega
  have hSat : φ.IsSatisfiable := by
    let _ : L.Structure (Fin 4) := witnessFin4Structure L
    refine ⟨Fin 4, ‹_›, ⟨0⟩, id, ?_⟩
    simp only [φ, witnessDepthThreeFormula, realize_existsGuarded]
    refine ⟨id, fun _ _ ↦ rfl, ?_, ?_⟩
    · change (0 : Fin 4) < 1; decide
    · refine ⟨id, fun _ _ ↦ rfl, ?_, ?_⟩
      · change (1 : Fin 4) < 2; decide
      · refine ⟨id, fun _ _ ↦ rfl, ?_, ?_⟩
        · change (2 : Fin 4) < 3; decide
        · change (2 : Fin 4) < 3; decide
  exact ⟨φ, hWG, hDepth, hNotSNF, wellGuarded_toScottNormalForm hWG,
    isScottNormalForm_toScottNormalForm φ, hSat,
    (isSatisfiable_iff_toScottNormalForm_isSatisfiable hWG).mp hSat⟩

end Witness

end GFFormula

end FirstOrder.Language
