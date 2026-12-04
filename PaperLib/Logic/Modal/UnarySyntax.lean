/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Logic.Modal.Defs

/-!
# Positive Unary Modal Languages and Operator-Family Relational Semantics

This module develops the syntax and relational operator-family semantics of negation-free
(positive) modal languages $\mathcal{L}_\Lambda(K)$ parameterized by an arbitrary unary similarity
type $\Lambda \subseteq O$ and an arbitrary propositional-variable index type $K$. All results are
proved unconditionally under standard Lean axioms.

- Positive unary modal syntax (`PaperLib.UnaryModalFormula`) with variable renaming (`mapVar`),
  simultaneous and single-variable substitution (`bindVar`, `substSingle`), similarity-type
  inclusions (`castLE`), modal depth (`modalDepth`), and list conjunctions/disjunctions
  (`conjList`, `disjList`).
- General operator-family Tarskian semantics directly on `SetRel W W` and `V : K → Set W`
  (`truthSetWith`, `SatisfiesWith`), semantic subsumption (`SubsumesWith`), logical equivalence
  (`LogEquivWith`), substitution congruence, a general bounded-morphism invariance criterion, and a
  `Digraph` bridge (`PaperLib.Digraph.SatisfiesWith`).
- Specialization to positive modal operators $\Box, \Diamond$ (`PaperLib.PosModalOp`,
  `PaperLib.PosModalOp.sem`), the embedding `PaperLib.UnaryModalFormula.toModalFormula` into
  `ModalFormula`, bounded-morphism and disjoint-union invariance, and sharp non-interdefinability
  of $\Box$ and $\Diamond$ without classical negation.

## Main definitions

- `PaperLib.UnaryModalFormula`, `PaperLib.UnaryModalFormula.mapVar`,
  `PaperLib.UnaryModalFormula.bindVar`, `PaperLib.UnaryModalFormula.substSingle`,
  `PaperLib.UnaryModalFormula.castLE`, `PaperLib.UnaryModalFormula.modalDepth`,
  `PaperLib.UnaryModalFormula.conjList`, `PaperLib.UnaryModalFormula.disjList`.
- `PaperLib.UnaryModalFormula.truthSetWith`, `PaperLib.UnaryModalFormula.SatisfiesWith`,
  `PaperLib.UnaryModalFormula.SubsumesWith`, `PaperLib.UnaryModalFormula.LogEquivWith`,
  `PaperLib.Digraph.SatisfiesWith`.
- `PaperLib.PosModalOp`, `PaperLib.PosModalOp.equivBool`, `PaperLib.PosModalOp.sem`,
  `PaperLib.UnaryModalFormula.toModalFormula`.

## Main results

- `PaperLib.UnaryModalFormula.truthSetWith_substSingle_congr`,
  `PaperLib.UnaryModalFormula.preimage_truthSetWith_of_opSem`,
  `PaperLib.UnaryModalFormula.satisfiesWith_iff_of_opSem`.
- `PaperLib.UnaryModalFormula.satisfies_toModalFormula_iff`,
  `PaperLib.SetRel.IsBoundedMorphism.satisfiesWith_pos_iff`,
  `PaperLib.UnaryModalFormula.exists_nontrivial_not_dia_only_equiv_box`,
  `PaperLib.UnaryModalFormula.not_exists_dia_only_equiv_box`,
  `PaperLib.UnaryModalFormula.exists_nontrivial_not_box_only_equiv_dia`,
  `PaperLib.UnaryModalFormula.not_exists_box_only_equiv_dia`.

## References

- J. M. Dunn, *Positive modal logic*, Studia Logica 55 (1995), 301–317,
  doi:10.1007/bf01061239.
- S. A. Celani and R. Jansana, *A new semantics for positive modal logic*,
  Notre Dame J. Formal Logic 38 (1997), 1–18, doi:10.1305/ndjfl/1039700693.
- S. A. Celani, *Priestley duality, a Sahlqvist theorem and a Goldblatt–Thomason theorem for
  positive modal logic*, Logic J. IGPL 7 (1999), 683–715, doi:10.1093/jigpal/7.6.683.
- P. Blackburn, M. de Rijke, and Y. Venema, *Modal Logic*, Cambridge Tracts in Theoretical
  Computer Science 53, Cambridge University Press, 2001, doi:10.1017/cbo9781107050884.

## Tags

modal logic, positive modal logic, unary modal syntax, operator-family semantics, bounded morphisms
-/

public section

namespace PaperLib

section UnaryModalSyntax

/- Explicit universe variables keep `K : Type u`, `Kᵢ : Type uᵢ` independent of `O : Type v`. -/
universe u u₁ u₂ u₃ v

/-- Positive modal formulas $\mathcal{L}_\Lambda(K)$ over a unary similarity type
$\Lambda \subseteq O$ and propositional-variable index type $K$. -/
inductive UnaryModalFormula {O : Type v} (Λ : Set O) (K : Type u) : Type (max u v)
  /-- Propositional variable $p_k$ for $k \in K$. -/
  | var (k : K) : UnaryModalFormula Λ K
  /-- Verum $\top$. -/
  | top : UnaryModalFormula Λ K
  /-- Falsum $\bot$. -/
  | bot : UnaryModalFormula Λ K
  /-- Conjunction $\varphi \land \psi$. -/
  | and (φ ψ : UnaryModalFormula Λ K) : UnaryModalFormula Λ K
  /-- Disjunction $\varphi \lor \psi$. -/
  | or (φ ψ : UnaryModalFormula Λ K) : UnaryModalFormula Λ K
  /-- Unary modal application $o(\varphi)$ for $o \in \Lambda$. -/
  | modal (o : O) (ho : o ∈ Λ) (φ : UnaryModalFormula Λ K) : UnaryModalFormula Λ K

namespace UnaryModalFormula

/-- Default formula $\top$ in `UnaryModalFormula`. -/
instance instInhabited {O : Type v} (Λ : Set O) (K : Type u) :
    Inhabited (UnaryModalFormula Λ K) := ⟨.top⟩

/-- `UnaryModalFormula` is nontrivial ($\top \ne \bot$). -/
instance instNontrivial {O : Type v} (Λ : Set O) (K : Type u) :
    Nontrivial (UnaryModalFormula Λ K) := ⟨⟨.top, .bot, by rintro ⟨⟩⟩⟩

variable {O : Type v} {Λ Λ₁ Λ₂ Λ₃ : Set O}
variable {K : Type u} {K₁ : Type u₁} {K₂ : Type u₂} {K₃ : Type u₃}

/-- Renaming of propositional variables along $f : K_1 \to K_2$. -/
@[expose, simp, grind =]
def mapVar (f : K₁ → K₂) : UnaryModalFormula Λ K₁ → UnaryModalFormula Λ K₂
  | .var k => .var (f k) | .top => .top | .bot => .bot
  | .and φ ψ => .and (φ.mapVar f) (ψ.mapVar f) | .or φ ψ => .or (φ.mapVar f) (ψ.mapVar f)
  | .modal o ho φ => .modal o ho (φ.mapVar f)

lemma mapVar_def (f : K₁ → K₂) (φ : UnaryModalFormula Λ K₁) :
    φ.mapVar f = match φ with
      | .var k => .var (f k) | .top => .top | .bot => .bot
      | .and ψ χ => .and (ψ.mapVar f) (χ.mapVar f) | .or ψ χ => .or (ψ.mapVar f) (χ.mapVar f)
      | .modal o ho ψ => .modal o ho (ψ.mapVar f) := by cases φ <;> rfl

/-- Variable renaming along `id` fixes every formula. -/
@[simp, grind =]
theorem mapVar_id (φ : UnaryModalFormula Λ K) : φ.mapVar id = φ := by induction φ <;> simp_all

/-- Variable renaming is functorial under function composition. -/
@[simp, grind =]
theorem mapVar_comp (f : K₁ → K₂) (g : K₂ → K₃) (φ : UnaryModalFormula Λ K₁) :
    (φ.mapVar f).mapVar g = φ.mapVar (g ∘ f) := by induction φ <;> simp_all

/-- Simultaneous formula substitution $\varphi[p_k \mapsto \sigma(k)]$. -/
@[expose, simp, grind =]
def bindVar (σ : K₁ → UnaryModalFormula Λ K₂) :
    UnaryModalFormula Λ K₁ → UnaryModalFormula Λ K₂
  | .var k => σ k | .top => .top | .bot => .bot
  | .and φ ψ => .and (φ.bindVar σ) (ψ.bindVar σ) | .or φ ψ => .or (φ.bindVar σ) (ψ.bindVar σ)
  | .modal o ho φ => .modal o ho (φ.bindVar σ)

lemma bindVar_def (σ : K₁ → UnaryModalFormula Λ K₂) (φ : UnaryModalFormula Λ K₁) :
    φ.bindVar σ = match φ with
      | .var k => σ k | .top => .top | .bot => .bot
      | .and ψ χ => .and (ψ.bindVar σ) (χ.bindVar σ) | .or ψ χ => .or (ψ.bindVar σ) (χ.bindVar σ)
      | .modal o ho ψ => .modal o ho (ψ.bindVar σ) := by cases φ <;> rfl

/-- Substituting each variable by itself leaves every formula unchanged. -/
@[simp, grind =]
theorem bindVar_var_left (φ : UnaryModalFormula Λ K) :
    φ.bindVar UnaryModalFormula.var = φ := by induction φ <;> simp_all

/-- Simultaneous substitution is associative with respect to Kleisli composition. -/
@[simp, grind =]
theorem bindVar_comp (σ : K₁ → UnaryModalFormula Λ K₂) (τ : K₂ → UnaryModalFormula Λ K₃)
    (φ : UnaryModalFormula Λ K₁) :
    (φ.bindVar σ).bindVar τ = φ.bindVar (fun k ↦ (σ k).bindVar τ) := by induction φ <;> simp_all

/-- Simultaneous substitution by renamed variables coincides with `UnaryModalFormula.mapVar`. -/
theorem bindVar_eq_mapVar (f : K₁ → K₂) (φ : UnaryModalFormula Λ K₁) :
    φ.bindVar (fun k ↦ .var (f k)) = φ.mapVar f := by induction φ <;> simp_all

/-- Single-variable substitution $\varphi[p \mapsto \gamma]$, replacing $p \in K$ by $\gamma$
while fixing all other propositional variables. -/
@[expose]
noncomputable def substSingle (φ : UnaryModalFormula Λ K) (p : K)
    (γ : UnaryModalFormula Λ K) : UnaryModalFormula Λ K :=
  φ.bindVar (fun q ↦ by classical exact if q = p then γ else .var q)

lemma substSingle_def (φ : UnaryModalFormula Λ K) (p : K) (γ : UnaryModalFormula Λ K) :
    φ.substSingle p γ = φ.bindVar (fun q ↦ by classical exact if q = p then γ else .var q) := rfl

@[simp, grind =] theorem substSingle_var_self (p : K) (γ : UnaryModalFormula Λ K) :
    (var p : UnaryModalFormula Λ K).substSingle p γ = γ := by classical simp [substSingle_def]

@[simp] theorem substSingle_var_ne {p q : K} (h : q ≠ p) (γ : UnaryModalFormula Λ K) :
    (var q : UnaryModalFormula Λ K).substSingle p γ = .var q := by
  classical simp [substSingle_def, h]

@[simp, grind =] theorem substSingle_top (p : K) (γ : UnaryModalFormula Λ K) :
    (top : UnaryModalFormula Λ K).substSingle p γ = .top := rfl

@[simp, grind =] theorem substSingle_bot (p : K) (γ : UnaryModalFormula Λ K) :
    (bot : UnaryModalFormula Λ K).substSingle p γ = .bot := rfl

@[simp, grind =] theorem substSingle_and (p : K) (γ φ ψ : UnaryModalFormula Λ K) :
    (φ.and ψ).substSingle p γ = (φ.substSingle p γ).and (ψ.substSingle p γ) := rfl

@[simp, grind =] theorem substSingle_or (p : K) (γ φ ψ : UnaryModalFormula Λ K) :
    (φ.or ψ).substSingle p γ = (φ.substSingle p γ).or (ψ.substSingle p γ) := rfl

@[simp, grind =] theorem substSingle_modal (p : K) (γ : UnaryModalFormula Λ K) (o : O) (ho : o ∈ Λ)
    (φ : UnaryModalFormula Λ K) :
    (modal o ho φ).substSingle p γ = .modal o ho (φ.substSingle p γ) := rfl

/-- Substituting $p \mapsto p$ leaves every formula unchanged. -/
@[simp] theorem substSingle_self (p : K) (φ : UnaryModalFormula Λ K) :
    φ.substSingle p (.var p) = φ := by
  induction φ with | var q => by_cases h : q = p <;> simp [h] | _ => simp_all

/-- Syntactic inclusion $\mathcal{L}_{\Lambda_1}(K) \hookrightarrow \mathcal{L}_{\Lambda_2}(K)$
induced by $\Lambda_1 \subseteq \Lambda_2$. -/
@[expose, simp, grind =]
def castLE (h : Λ₁ ⊆ Λ₂) : UnaryModalFormula Λ₁ K → UnaryModalFormula Λ₂ K
  | .var k => .var k | .top => .top | .bot => .bot
  | .and φ ψ => .and (φ.castLE h) (ψ.castLE h) | .or φ ψ => .or (φ.castLE h) (ψ.castLE h)
  | .modal o ho φ => .modal o (h ho) (φ.castLE h)

lemma castLE_def (h : Λ₁ ⊆ Λ₂) (φ : UnaryModalFormula Λ₁ K) :
    φ.castLE h = match φ with
      | .var k => .var k | .top => .top | .bot => .bot
      | .and ψ χ => .and (ψ.castLE h) (χ.castLE h) | .or ψ χ => .or (ψ.castLE h) (χ.castLE h)
      | .modal o ho ψ => .modal o (h ho) (ψ.castLE h) := by cases φ <;> rfl

/-- Similarity-type inclusion along `Set.Subset.rfl` is the identity map. -/
@[simp, grind =] theorem castLE_rfl (φ : UnaryModalFormula Λ K) :
    φ.castLE Set.Subset.rfl = φ := by induction φ <;> simp_all

/-- Similarity-type inclusions compose along transitivity of $\subseteq$. -/
@[simp, grind =] theorem castLE_castLE (h₁₂ : Λ₁ ⊆ Λ₂) (h₂₃ : Λ₂ ⊆ Λ₃)
    (φ : UnaryModalFormula Λ₁ K) :
    (φ.castLE h₁₂).castLE h₂₃ = φ.castLE (h₁₂.trans h₂₃) := by induction φ <;> simp_all

/-- Every similarity-type inclusion `UnaryModalFormula.castLE` is injective. -/
theorem castLE_injective (h : Λ₁ ⊆ Λ₂) : Function.Injective (castLE (K := K) h) := by
  intro φ ψ hEq
  induction φ generalizing ψ with
  | var _ | top | bot => cases ψ <;> simp_all
  | and _ _ ih₁ ih₂ =>
    cases ψ with
    | and _ _ => simp only [castLE, and.injEq] at hEq; exact congrArg₂ _ (ih₁ hEq.1) (ih₂ hEq.2)
    | _ => simp at hEq
  | or _ _ ih₁ ih₂ =>
    cases ψ with
    | or _ _ => simp only [castLE, or.injEq] at hEq; exact congrArg₂ _ (ih₁ hEq.1) (ih₂ hEq.2)
    | _ => simp at hEq
  | modal _ _ _ ih =>
    cases ψ with
    | modal _ _ _ =>
      simp only [castLE, modal.injEq] at hEq; rcases hEq with ⟨rfl, hφ⟩; rw [ih hφ]
    | _ => simp at hEq

/-- Modal operator nesting depth $\mathrm{md}(\varphi) \in \mathbb{N}$. -/
@[expose, simp, grind =]
def modalDepth : UnaryModalFormula Λ K → ℕ
  | .var _ => 0 | .top => 0 | .bot => 0
  | .and φ ψ => max φ.modalDepth ψ.modalDepth | .or φ ψ => max φ.modalDepth ψ.modalDepth
  | .modal _ _ φ => φ.modalDepth + 1

lemma modalDepth_def (φ : UnaryModalFormula Λ K) :
    φ.modalDepth = match φ with
      | .var _ => 0 | .top => 0 | .bot => 0
      | .and ψ χ => max ψ.modalDepth χ.modalDepth | .or ψ χ => max ψ.modalDepth χ.modalDepth
      | .modal _ _ ψ => ψ.modalDepth + 1 := by cases φ <;> rfl

/-- Variable renaming preserves modal depth. -/
@[simp, grind =] theorem modalDepth_mapVar (f : K₁ → K₂) (φ : UnaryModalFormula Λ K₁) :
    (φ.mapVar f).modalDepth = φ.modalDepth := by induction φ <;> simp_all

/-- Similarity-type inclusion preserves modal depth. -/
@[simp, grind =] theorem modalDepth_castLE (h : Λ₁ ⊆ Λ₂) (φ : UnaryModalFormula Λ₁ K) :
    (φ.castLE h).modalDepth = φ.modalDepth := by induction φ <;> simp_all

/-- Finite conjunction $\bigwedge_{\varphi \in l} \varphi$, defaulting to $\top$ on `[]`. -/
@[expose]
def conjList : List (UnaryModalFormula Λ K) → UnaryModalFormula Λ K
  | [] => .top | φ :: l => .and φ (conjList l)

lemma conjList_def (l : List (UnaryModalFormula Λ K)) :
    conjList l = match l with | [] => .top | φ :: tl => .and φ (conjList tl) := by cases l <;> rfl

@[simp, grind =] theorem conjList_nil : conjList ([] : List (UnaryModalFormula Λ K)) = .top := rfl

@[simp, grind =]
theorem conjList_cons (φ : UnaryModalFormula Λ K) (l : List (UnaryModalFormula Λ K)) :
    conjList (φ :: l) = .and φ (conjList l) := rfl

/-- Finite disjunction $\bigvee_{\varphi \in l} \varphi$, defaulting to $\bot$ on `[]`. -/
@[expose]
def disjList : List (UnaryModalFormula Λ K) → UnaryModalFormula Λ K
  | [] => .bot | φ :: l => .or φ (disjList l)

lemma disjList_def (l : List (UnaryModalFormula Λ K)) :
    disjList l = match l with | [] => .bot | φ :: tl => .or φ (disjList tl) := by cases l <;> rfl

@[simp, grind =] theorem disjList_nil : disjList ([] : List (UnaryModalFormula Λ K)) = .bot := rfl

@[simp, grind =]
theorem disjList_cons (φ : UnaryModalFormula Λ K) (l : List (UnaryModalFormula Λ K)) :
    disjList (φ :: l) = .or φ (disjList l) := rfl

end UnaryModalFormula

end UnaryModalSyntax

section OperatorFamilySemantics

/- Explicit universe variables keep `K`, `O`, and world carriers `W`, `Wᵢ` independent. -/
universe u u₁ u₂ v w w₁ w₂ w₃

namespace UnaryModalFormula

variable {O : Type v} {Λ Λ₁ Λ₂ : Set O} {K : Type u} {K₁ : Type u₁} {K₂ : Type u₂}
variable {W : Type w} {W₁ : Type w₁} {W₂ : Type w₂} {W₃ : Type w₃}

/-- Truth set $\llbracket \varphi \rrbracket^{\mathrm{opSem}}_{R, V} \subseteq W$ of
$\varphi \in \mathcal{L}_\Lambda(K)$ under operator interpretation `opSem`, accessibility
`R : SetRel W W`, and valuation `V : K → Set W`. -/
@[expose, simp, grind =]
def truthSetWith (opSem : O → SetRel W W → Set W → Set W) (R : SetRel W W) (V : K → Set W) :
    UnaryModalFormula Λ K → Set W
  | .var k => V k | .top => Set.univ | .bot => ∅
  | .and φ ψ => φ.truthSetWith opSem R V ∩ ψ.truthSetWith opSem R V
  | .or φ ψ => φ.truthSetWith opSem R V ∪ ψ.truthSetWith opSem R V
  | .modal o _ φ => opSem o R (φ.truthSetWith opSem R V)

lemma truthSetWith_def (opSem : O → SetRel W W → Set W → Set W) (R : SetRel W W) (V : K → Set W)
    (φ : UnaryModalFormula Λ K) :
    φ.truthSetWith opSem R V = match φ with
      | .var k => V k | .top => Set.univ | .bot => ∅
      | .and ψ χ => ψ.truthSetWith opSem R V ∩ χ.truthSetWith opSem R V
      | .or ψ χ => ψ.truthSetWith opSem R V ∪ χ.truthSetWith opSem R V
      | .modal o _ ψ => opSem o R (ψ.truthSetWith opSem R V) := by cases φ <;> rfl

/-- Operator-family Tarskian satisfaction $(W, R, V), w \models_{\mathrm{opSem}} \varphi$. -/
@[expose]
def SatisfiesWith (opSem : O → SetRel W W → Set W → Set W) (R : SetRel W W) (V : K → Set W)
    (w : W) (φ : UnaryModalFormula Λ K) : Prop :=
  w ∈ φ.truthSetWith opSem R V

lemma satisfiesWith_def (opSem : O → SetRel W W → Set W → Set W) (R : SetRel W W) (V : K → Set W)
    (w : W) (φ : UnaryModalFormula Λ K) :
    φ.SatisfiesWith opSem R V w = (w ∈ φ.truthSetWith opSem R V) := rfl

section SingleModelClauses

variable {opSem : O → SetRel W W → Set W → Set W} {R : SetRel W W} {V : K → Set W} {w : W}

lemma satisfiesWith_iff {φ : UnaryModalFormula Λ K} :
    φ.SatisfiesWith opSem R V w ↔ w ∈ φ.truthSetWith opSem R V := Iff.rfl

@[simp, grind =] theorem truthSetWith_castLE (h : Λ₁ ⊆ Λ₂) (φ : UnaryModalFormula Λ₁ K) :
    (φ.castLE h).truthSetWith opSem R V = φ.truthSetWith opSem R V := by induction φ <;> simp_all

@[simp, grind =] theorem truthSetWith_mapVar {V₂ : K₂ → Set W} (f : K₁ → K₂)
    (φ : UnaryModalFormula Λ K₁) :
    (φ.mapVar f).truthSetWith opSem R V₂ = φ.truthSetWith opSem R (V₂ ∘ f) := by
  induction φ <;> simp_all

@[simp, grind =] theorem truthSetWith_bindVar {V₂ : K₂ → Set W}
    (σ : K₁ → UnaryModalFormula Λ K₂) (φ : UnaryModalFormula Λ K₁) :
    (φ.bindVar σ).truthSetWith opSem R V₂ =
      φ.truthSetWith opSem R (fun k ↦ (σ k).truthSetWith opSem R V₂) := by
  induction φ <;> simp_all

@[simp, grind =] theorem truthSetWith_substSingle (p : K) (γ φ : UnaryModalFormula Λ K) :
    (φ.substSingle p γ).truthSetWith opSem R V =
      φ.truthSetWith opSem R
        (fun q ↦ by classical exact if q = p then γ.truthSetWith opSem R V else V q) := by
  rw [substSingle_def, truthSetWith_bindVar]; congr 1; funext q; classical split_ifs <;> rfl

/-- General substitution congruence theorem: replacing $p$ by formulas $\alpha, \beta$ with equal
truth sets under `(opSem, R, V)` produces equal truth sets for every context formula $\varphi$. -/
theorem truthSetWith_substSingle_congr (p : K) {α β : UnaryModalFormula Λ K}
    (h : α.truthSetWith opSem R V = β.truthSetWith opSem R V) (φ : UnaryModalFormula Λ K) :
    (φ.substSingle p α).truthSetWith opSem R V = (φ.substSingle p β).truthSetWith opSem R V := by
  simp only [truthSetWith_substSingle, h]

@[simp, grind =] theorem satisfiesWith_var {k : K} :
    (var k : UnaryModalFormula Λ K).SatisfiesWith opSem R V w ↔ w ∈ V k := Iff.rfl

@[simp] theorem satisfiesWith_top (opSem : O → SetRel W W → Set W → Set W) (R : SetRel W W)
    (V : K → Set W) (w : W) : (top : UnaryModalFormula Λ K).SatisfiesWith opSem R V w := trivial

@[simp] theorem satisfiesWith_bot (opSem : O → SetRel W W → Set W → Set W) (R : SetRel W W)
    (V : K → Set W) (w : W) : ¬ (bot : UnaryModalFormula Λ K).SatisfiesWith opSem R V w := id

@[simp, grind =] theorem satisfiesWith_and {φ ψ : UnaryModalFormula Λ K} :
    (φ.and ψ).SatisfiesWith opSem R V w ↔
      φ.SatisfiesWith opSem R V w ∧ ψ.SatisfiesWith opSem R V w := Iff.rfl

@[simp, grind =] theorem satisfiesWith_or {φ ψ : UnaryModalFormula Λ K} :
    (φ.or ψ).SatisfiesWith opSem R V w ↔
      φ.SatisfiesWith opSem R V w ∨ ψ.SatisfiesWith opSem R V w := Iff.rfl

@[simp, grind =] theorem satisfiesWith_modal {o : O} {ho : o ∈ Λ} {φ : UnaryModalFormula Λ K} :
    (modal o ho φ).SatisfiesWith opSem R V w ↔ w ∈ opSem o R (φ.truthSetWith opSem R V) := Iff.rfl

@[simp, grind =] theorem satisfiesWith_conjList {l : List (UnaryModalFormula Λ K)} :
    (conjList l).SatisfiesWith opSem R V w ↔ ∀ φ ∈ l, φ.SatisfiesWith opSem R V w := by
  induction l with | nil => simp | cons _ _ ih => simp [ih]

@[simp, grind =] theorem satisfiesWith_disjList {l : List (UnaryModalFormula Λ K)} :
    (disjList l).SatisfiesWith opSem R V w ↔ ∃ φ ∈ l, φ.SatisfiesWith opSem R V w := by
  induction l with | nil => simp | cons _ _ ih => simp [ih]

@[simp, grind =] theorem satisfiesWith_castLE (h : Λ₁ ⊆ Λ₂) (φ : UnaryModalFormula Λ₁ K) :
    (φ.castLE h).SatisfiesWith opSem R V w ↔ φ.SatisfiesWith opSem R V w := by
  simp only [satisfiesWith_iff, truthSetWith_castLE]

@[simp, grind =] theorem satisfiesWith_mapVar {V₂ : K₂ → Set W} (f : K₁ → K₂)
    (φ : UnaryModalFormula Λ K₁) :
    (φ.mapVar f).SatisfiesWith opSem R V₂ w ↔ φ.SatisfiesWith opSem R (V₂ ∘ f) w := by
  simp only [satisfiesWith_iff, truthSetWith_mapVar]

@[simp, grind =] theorem satisfiesWith_bindVar {V₂ : K₂ → Set W}
    (σ : K₁ → UnaryModalFormula Λ K₂) (φ : UnaryModalFormula Λ K₁) :
    (φ.bindVar σ).SatisfiesWith opSem R V₂ w ↔
      φ.SatisfiesWith opSem R (fun k ↦ (σ k).truthSetWith opSem R V₂) w := by
  simp only [satisfiesWith_iff, truthSetWith_bindVar]

@[simp, grind =] theorem satisfiesWith_substSingle (p : K) (γ φ : UnaryModalFormula Λ K) :
    (φ.substSingle p γ).SatisfiesWith opSem R V w ↔
      φ.SatisfiesWith opSem R
        (fun q ↦ by classical exact if q = p then γ.truthSetWith opSem R V else V q) w := by
  simp only [satisfiesWith_iff, truthSetWith_substSingle]

/-- Pointwise substitution congruence for `UnaryModalFormula.SatisfiesWith`. -/
theorem satisfiesWith_substSingle_congr (p : K) {α β : UnaryModalFormula Λ K}
    (h : α.truthSetWith opSem R V = β.truthSetWith opSem R V) (φ : UnaryModalFormula Λ K) :
    (φ.substSingle p α).SatisfiesWith opSem R V w ↔
      (φ.substSingle p β).SatisfiesWith opSem R V w := by
  rw [satisfiesWith_iff, satisfiesWith_iff, truthSetWith_substSingle_congr p h φ]

end SingleModelClauses

section SubsumptionAndInvariance

variable {opSem₁ : O → SetRel W₁ W₁ → Set W₁ → Set W₁} {R₁ : SetRel W₁ W₁} {V₁ : K → Set W₁}
  {w₁ : W₁}
variable {opSem₂ : O → SetRel W₂ W₂ → Set W₂ → Set W₂} {R₂ : SetRel W₂ W₂} {V₂ : K → Set W₂}
  {w₂ : W₂}
variable {opSem₃ : O → SetRel W₃ W₃ → Set W₃ → Set W₃} {R₃ : SetRel W₃ W₃} {V₃ : K → Set W₃}
  {w₃ : W₃}

/-- Pointed semantic subsumption $(R_1, V_1, w_1) \preceq_\Lambda (R_2, V_2, w_2)$: every
$\mathcal{L}_\Lambda(K)$-formula satisfied at $w_1$ is satisfied at $w_2$. -/
@[expose]
def SubsumesWith (Λ : Set O)
    (opSem₁ : O → SetRel W₁ W₁ → Set W₁ → Set W₁) (R₁ : SetRel W₁ W₁) (V₁ : K → Set W₁) (w₁ : W₁)
    (opSem₂ : O → SetRel W₂ W₂ → Set W₂ → Set W₂) (R₂ : SetRel W₂ W₂) (V₂ : K → Set W₂) (w₂ : W₂) :
    Prop :=
  ∀ φ : UnaryModalFormula Λ K,
    φ.SatisfiesWith opSem₁ R₁ V₁ w₁ → φ.SatisfiesWith opSem₂ R₂ V₂ w₂

lemma subsumesWith_def (Λ : Set O)
    (opSem₁ : O → SetRel W₁ W₁ → Set W₁ → Set W₁) (R₁ : SetRel W₁ W₁) (V₁ : K → Set W₁) (w₁ : W₁)
    (opSem₂ : O → SetRel W₂ W₂ → Set W₂ → Set W₂) (R₂ : SetRel W₂ W₂) (V₂ : K → Set W₂) (w₂ : W₂) :
    SubsumesWith Λ opSem₁ R₁ V₁ w₁ opSem₂ R₂ V₂ w₂ =
      (∀ φ : UnaryModalFormula Λ K,
        φ.SatisfiesWith opSem₁ R₁ V₁ w₁ → φ.SatisfiesWith opSem₂ R₂ V₂ w₂) := rfl

@[grind =] theorem subsumesWith_iff :
    SubsumesWith Λ opSem₁ R₁ V₁ w₁ opSem₂ R₂ V₂ w₂ ↔
      ∀ φ : UnaryModalFormula Λ K,
        φ.SatisfiesWith opSem₁ R₁ V₁ w₁ → φ.SatisfiesWith opSem₂ R₂ V₂ w₂ := Iff.rfl

/-- Reflexivity of `UnaryModalFormula.SubsumesWith`. -/
theorem SubsumesWith.refl (Λ : Set O) (opSem : O → SetRel W W → Set W → Set W) (R : SetRel W W)
    (V : K → Set W) (w : W) : SubsumesWith Λ opSem R V w opSem R V w := fun _ h ↦ h

/-- Transitivity of `UnaryModalFormula.SubsumesWith`. -/
theorem SubsumesWith.trans (h₁₂ : SubsumesWith Λ opSem₁ R₁ V₁ w₁ opSem₂ R₂ V₂ w₂)
    (h₂₃ : SubsumesWith Λ opSem₂ R₂ V₂ w₂ opSem₃ R₃ V₃ w₃) :
    SubsumesWith Λ opSem₁ R₁ V₁ w₁ opSem₃ R₃ V₃ w₃ := fun φ h ↦ h₂₃ φ (h₁₂ φ h)

/-- Antitonicity of `UnaryModalFormula.SubsumesWith` in $\Lambda$. -/
theorem SubsumesWith.anti (hΛ : Λ₁ ⊆ Λ₂)
    (h : SubsumesWith Λ₂ opSem₁ R₁ V₁ w₁ opSem₂ R₂ V₂ w₂) :
    SubsumesWith Λ₁ opSem₁ R₁ V₁ w₁ opSem₂ R₂ V₂ w₂ :=
  fun φ hφ ↦ (satisfiesWith_castLE hΛ φ).mp (h (φ.castLE hΛ) ((satisfiesWith_castLE hΛ φ).mpr hφ))

/-- Pointed $\mathcal{L}_\Lambda$-logical equivalence between `(opSem₁, R₁, V₁, w₁)` and
`(opSem₂, R₂, V₂, w₂)`. -/
@[expose]
def LogEquivWith (Λ : Set O)
    (opSem₁ : O → SetRel W₁ W₁ → Set W₁ → Set W₁) (R₁ : SetRel W₁ W₁) (V₁ : K → Set W₁) (w₁ : W₁)
    (opSem₂ : O → SetRel W₂ W₂ → Set W₂ → Set W₂) (R₂ : SetRel W₂ W₂) (V₂ : K → Set W₂) (w₂ : W₂) :
    Prop :=
  ∀ φ : UnaryModalFormula Λ K,
    φ.SatisfiesWith opSem₁ R₁ V₁ w₁ ↔ φ.SatisfiesWith opSem₂ R₂ V₂ w₂

lemma logEquivWith_def (Λ : Set O)
    (opSem₁ : O → SetRel W₁ W₁ → Set W₁ → Set W₁) (R₁ : SetRel W₁ W₁) (V₁ : K → Set W₁) (w₁ : W₁)
    (opSem₂ : O → SetRel W₂ W₂ → Set W₂ → Set W₂) (R₂ : SetRel W₂ W₂) (V₂ : K → Set W₂) (w₂ : W₂) :
    LogEquivWith Λ opSem₁ R₁ V₁ w₁ opSem₂ R₂ V₂ w₂ =
      (∀ φ : UnaryModalFormula Λ K,
        φ.SatisfiesWith opSem₁ R₁ V₁ w₁ ↔ φ.SatisfiesWith opSem₂ R₂ V₂ w₂) := rfl

@[grind =] theorem logEquivWith_iff :
    LogEquivWith Λ opSem₁ R₁ V₁ w₁ opSem₂ R₂ V₂ w₂ ↔
      ∀ φ : UnaryModalFormula Λ K,
        φ.SatisfiesWith opSem₁ R₁ V₁ w₁ ↔ φ.SatisfiesWith opSem₂ R₂ V₂ w₂ := Iff.rfl

/-- Logical equivalence holds iff mutual subsumption holds in both directions. -/
theorem logEquivWith_iff_subsumesWith_and :
    LogEquivWith Λ opSem₁ R₁ V₁ w₁ opSem₂ R₂ V₂ w₂ ↔
      SubsumesWith Λ opSem₁ R₁ V₁ w₁ opSem₂ R₂ V₂ w₂ ∧
        SubsumesWith Λ opSem₂ R₂ V₂ w₂ opSem₁ R₁ V₁ w₁ :=
  ⟨fun h ↦ ⟨fun φ ↦ (h φ).mp, fun φ ↦ (h φ).mpr⟩, fun ⟨h₁, h₂⟩ φ ↦ ⟨h₁ φ, h₂ φ⟩⟩

/-- Reflexivity of `UnaryModalFormula.LogEquivWith`. -/
theorem LogEquivWith.refl (Λ : Set O) (opSem : O → SetRel W W → Set W → Set W) (R : SetRel W W)
    (V : K → Set W) (w : W) : LogEquivWith Λ opSem R V w opSem R V w := fun _ ↦ Iff.rfl

/-- Symmetry of `UnaryModalFormula.LogEquivWith`. -/
theorem LogEquivWith.symm (h : LogEquivWith Λ opSem₁ R₁ V₁ w₁ opSem₂ R₂ V₂ w₂) :
    LogEquivWith Λ opSem₂ R₂ V₂ w₂ opSem₁ R₁ V₁ w₁ := fun φ ↦ (h φ).symm

/-- Transitivity of `UnaryModalFormula.LogEquivWith`. -/
theorem LogEquivWith.trans (h₁₂ : LogEquivWith Λ opSem₁ R₁ V₁ w₁ opSem₂ R₂ V₂ w₂)
    (h₂₃ : LogEquivWith Λ opSem₂ R₂ V₂ w₂ opSem₃ R₃ V₃ w₃) :
    LogEquivWith Λ opSem₁ R₁ V₁ w₁ opSem₃ R₃ V₃ w₃ := fun φ ↦ (h₁₂ φ).trans (h₂₃ φ)

/-- Antitonicity of `UnaryModalFormula.LogEquivWith` in $\Lambda$. -/
theorem LogEquivWith.anti (hΛ : Λ₁ ⊆ Λ₂)
    (h : LogEquivWith Λ₂ opSem₁ R₁ V₁ w₁ opSem₂ R₂ V₂ w₂) :
    LogEquivWith Λ₁ opSem₁ R₁ V₁ w₁ opSem₂ R₂ V₂ w₂ :=
  fun φ ↦ (satisfiesWith_castLE hΛ φ).symm.trans
    ((h (φ.castLE hΛ)).trans (satisfiesWith_castLE hΛ φ))

/-- General bounded-morphism invariance criterion for operator-family truth sets: any map
$f : W_1 \to W_2$ preserving and reflecting atomic valuations and commuting with every
$o \in \Lambda$ via preimages pulls back every truth set of $\mathcal{L}_\Lambda(K)$. -/
theorem preimage_truthSetWith_of_opSem {f : W₁ → W₂}
    (hval : ∀ (k : K) (w : W₁), w ∈ V₁ k ↔ f w ∈ V₂ k)
    (hop : ∀ o ∈ Λ, ∀ X : Set W₂, f ⁻¹' opSem₂ o R₂ X = opSem₁ o R₁ (f ⁻¹' X))
    (φ : UnaryModalFormula Λ K) :
    f ⁻¹' φ.truthSetWith opSem₂ R₂ V₂ = φ.truthSetWith opSem₁ R₁ V₁ := by
  induction φ with
  | var k => ext w; exact (hval k w).symm
  | top | bot => rfl
  | and _ _ ih₁ ih₂ => simp only [truthSetWith, Set.preimage_inter, ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp only [truthSetWith, Set.preimage_union, ih₁, ih₂]
  | modal o ho _ ih => simp only [truthSetWith, hop o ho, ih]

/-- General bounded-morphism satisfaction invariance criterion for $\mathcal{L}_\Lambda(K)$. -/
theorem satisfiesWith_iff_of_opSem {f : W₁ → W₂}
    (hval : ∀ (k : K) (w : W₁), w ∈ V₁ k ↔ f w ∈ V₂ k)
    (hop : ∀ o ∈ Λ, ∀ X : Set W₂, f ⁻¹' opSem₂ o R₂ X = opSem₁ o R₁ (f ⁻¹' X))
    (w : W₁) (φ : UnaryModalFormula Λ K) :
    φ.SatisfiesWith opSem₂ R₂ V₂ (f w) ↔ φ.SatisfiesWith opSem₁ R₁ V₁ w := by
  change w ∈ f ⁻¹' φ.truthSetWith opSem₂ R₂ V₂ ↔ w ∈ φ.truthSetWith opSem₁ R₁ V₁
  rw [preimage_truthSetWith_of_opSem hval hop φ]

/-- General bounded-morphism logical equivalence criterion induced by
`UnaryModalFormula.satisfiesWith_iff_of_opSem`. -/
theorem logEquivWith_of_opSem {f : W₁ → W₂}
    (hval : ∀ (k : K) (w : W₁), w ∈ V₁ k ↔ f w ∈ V₂ k)
    (hop : ∀ o ∈ Λ, ∀ X : Set W₂, f ⁻¹' opSem₂ o R₂ X = opSem₁ o R₁ (f ⁻¹' X)) (w : W₁) :
    LogEquivWith Λ opSem₁ R₁ V₁ w opSem₂ R₂ V₂ (f w) :=
  fun φ ↦ (satisfiesWith_iff_of_opSem hval hop w φ).symm

end SubsumptionAndInvariance

end UnaryModalFormula

namespace Digraph

variable {O : Type v} {Λ : Set O} {K : Type u} {W : Type w}

/-- Operator-family satisfaction $(G, V), w \models_{\mathrm{opSem}} \varphi$ on a directed graph
`G : Digraph W`, defined via `Digraph.toSetRel`. -/
@[expose]
def SatisfiesWith (opSem : O → SetRel W W → Set W → Set W) (G : Digraph W) (V : K → Set W)
    (w : W) (φ : UnaryModalFormula Λ K) : Prop :=
  φ.SatisfiesWith opSem G.toSetRel V w

lemma satisfiesWith_def (opSem : O → SetRel W W → Set W → Set W) (G : Digraph W) (V : K → Set W)
    (w : W) (φ : UnaryModalFormula Λ K) :
    SatisfiesWith opSem G V w φ = φ.SatisfiesWith opSem G.toSetRel V w := rfl

@[simp, grind =] theorem satisfiesWith_iff {opSem : O → SetRel W W → Set W → Set W} {G : Digraph W}
    {V : K → Set W} {w : W} {φ : UnaryModalFormula Λ K} :
    SatisfiesWith opSem G V w φ ↔ φ.SatisfiesWith opSem G.toSetRel V w := Iff.rfl

end Digraph

end OperatorFamilySemantics

section PositiveModalSpecialization

/- Explicit universe variables keep `K : Type u` independent of world carriers `W`, `W₁`, `W₂`. -/
universe u w w₁ w₂

/-- The two positive modal operators $\Box$ (necessity) and $\Diamond$ (possibility). -/
inductive PosModalOp : Type
  /-- Necessity $\Box$. -/
  | box : PosModalOp
  /-- Possibility $\Diamond$. -/
  | dia : PosModalOp

namespace PosModalOp

/-- Default positive modal operator $\Box$. -/
instance instInhabited : Inhabited PosModalOp := ⟨.box⟩

/-- `PosModalOp` is nontrivial ($\Box \ne \Diamond$). -/
instance instNontrivial : Nontrivial PosModalOp := ⟨⟨.box, .dia, by rintro ⟨⟩⟩⟩

/-- Conversion from `PosModalOp` to `Bool` ($\Box \mapsto \mathrm{false}$,
$\Diamond \mapsto \mathrm{true}$). -/
@[expose, simp, grind =] def toBool : PosModalOp → Bool | .box => false | .dia => true

lemma toBool_def (o : PosModalOp) :
    o.toBool = match o with | .box => false | .dia => true := by cases o <;> rfl

/-- Conversion from `Bool` to `PosModalOp` ($\mathrm{false} \mapsto \Box$,
$\mathrm{true} \mapsto \Diamond$). -/
@[expose, simp, grind =] def ofBool : Bool → PosModalOp | false => .box | true => .dia

lemma ofBool_def (b : Bool) :
    ofBool b = match b with | false => .box | true => .dia := by cases b <;> rfl

/-- Canonical bijection between `PosModalOp` and `Bool`. -/
@[expose]
def equivBool : PosModalOp ≃ Bool where
  toFun := toBool
  invFun := ofBool
  left_inv | .box => rfl | .dia => rfl
  right_inv | false => rfl | true => rfl

@[simp, grind =] theorem equivBool_apply (o : PosModalOp) : equivBool o = o.toBool := rfl

@[simp, grind =] theorem equivBool_symm_apply (b : Bool) : equivBool.symm b = ofBool b := rfl

/-- Kernel-reducible `DecidableEq` on `PosModalOp` induced by `PosModalOp.equivBool`. -/
@[instance_reducible]
def instDecidableEq : DecidableEq PosModalOp :=
  fun x y ↦ decidable_of_iff (equivBool x = equivBool y) equivBool.injective.eq_iff

attribute [instance] instDecidableEq

/-- `Fintype` instance on `PosModalOp` induced by `PosModalOp.equivBool`. -/
instance instFintype : Fintype PosModalOp := Fintype.ofEquiv Bool equivBool.symm

/-- Standard Kripke operator-family interpretation of `PosModalOp` on `R : SetRel W W`. -/
@[expose, simp, grind =]
def sem {W : Type w} : PosModalOp → SetRel W W → Set W → Set W
  | .box, R, X => {w : W | ∀ v : W, (w, v) ∈ R → v ∈ X}
  | .dia, R, X => {w : W | ∃ v : W, (w, v) ∈ R ∧ v ∈ X}

lemma sem_def {W : Type w} (o : PosModalOp) (R : SetRel W W) (X : Set W) :
    sem o R X = match o with
      | .box => {w : W | ∀ v : W, (w, v) ∈ R → v ∈ X}
      | .dia => {w : W | ∃ v : W, (w, v) ∈ R ∧ v ∈ X} := by cases o <;> rfl

/-- `PosModalOp.sem .box` coincides with `SetRel.core`. -/
theorem sem_box_eq_core {W : Type w} (R : SetRel W W) (X : Set W) :
    sem .box R X = R.core X := rfl

/-- `PosModalOp.sem .dia` coincides with `SetRel.preimage`. -/
theorem sem_dia_eq_preimage {W : Type w} (R : SetRel W W) (X : Set W) :
    sem .dia R X = R.preimage X := by ext w; simp [SetRel.mem_preimage, and_comm]

/-- Both positive modal operators are monotone with respect to subset inclusion. -/
theorem sem_mono {W : Type w} (o : PosModalOp) (R : SetRel W W) {X Y : Set W} (h : X ⊆ Y) :
    sem o R X ⊆ sem o R Y := by
  cases o with
  | box => exact fun _ hw v hv ↦ h (hw v hv)
  | dia => exact fun _ ⟨v, hv, hvX⟩ ↦ ⟨v, hv, h hvX⟩

/-- Every bounded morphism commutes with `PosModalOp.sem` via preimages. -/
theorem preimage_sem_of_isBoundedMorphism {K : Type u} {W₁ : Type w₁} {W₂ : Type w₂}
    {R₁ : SetRel W₁ W₁} {V₁ : K → Set W₁} {R₂ : SetRel W₂ W₂} {V₂ : K → Set W₂}
    {f : W₁ → W₂} (hf : R₁.IsBoundedMorphism V₁ R₂ V₂ f) (o : PosModalOp) (X : Set W₂) :
    f ⁻¹' sem o R₂ X = sem o R₁ (f ⁻¹' X) := by
  cases o with
  | box =>
    ext w; refine ⟨fun h v hv ↦ h (f v) (hf.forth hv), fun h u hu ↦ ?_⟩
    obtain ⟨v, hv, rfl⟩ := hf.back hu; exact h v hv
  | dia =>
    ext w; refine ⟨fun ⟨u, hu, huX⟩ ↦ ?_, fun ⟨v, hv, hvX⟩ ↦ ⟨f v, hf.forth hv, hvX⟩⟩
    obtain ⟨v, hv, rfl⟩ := hf.back hu; exact ⟨v, hv, huX⟩

end PosModalOp

namespace UnaryModalFormula

variable {Λ Λ₁ Λ₂ : Set PosModalOp} {K : Type u} {W : Type w} {W₁ : Type w₁} {W₂ : Type w₂}

/-- Embedding of positive modal formulas $\mathcal{L}_\Lambda(K)$
($\Lambda \subseteq \{\Box, \Diamond\}$) into `ModalFormula K`. -/
@[expose, simp, grind =]
def toModalFormula : UnaryModalFormula Λ K → ModalFormula K
  | .var k => .var k | .top => .top | .bot => .bot
  | .and φ ψ => .and φ.toModalFormula ψ.toModalFormula
  | .or φ ψ => .or φ.toModalFormula ψ.toModalFormula
  | .modal .box _ φ => .box φ.toModalFormula | .modal .dia _ φ => .dia φ.toModalFormula

lemma toModalFormula_def (φ : UnaryModalFormula Λ K) :
    φ.toModalFormula = match φ with
      | .var k => .var k | .top => .top | .bot => .bot
      | .and ψ χ => .and ψ.toModalFormula χ.toModalFormula
      | .or ψ χ => .or ψ.toModalFormula χ.toModalFormula
      | .modal .box _ ψ => .box ψ.toModalFormula | .modal .dia _ ψ => .dia ψ.toModalFormula := by
  cases φ with | modal o _ _ => cases o <;> rfl | _ => rfl

@[simp, grind =] theorem toModalFormula_castLE (h : Λ₁ ⊆ Λ₂) (φ : UnaryModalFormula Λ₁ K) :
    (φ.castLE h).toModalFormula = φ.toModalFormula := by
  induction φ with | modal o _ _ ih => cases o <;> simp [ih] | _ => simp_all

/-- Classical truth sets of embedded positive modal formulas equal `truthSetWith PosModalOp.sem`.
-/
@[simp, grind =] theorem truthSet_toModalFormula (R : SetRel W W) (V : K → Set W)
    (φ : UnaryModalFormula Λ K) :
    φ.toModalFormula.truthSet R V = φ.truthSetWith PosModalOp.sem R V := by
  induction φ with
  | var _ | top | bot => rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | modal o _ _ ih => cases o <;> simp [ih]

/-- Classical satisfaction of `φ.toModalFormula` coincides with `SatisfiesWith PosModalOp.sem`. -/
@[simp, grind =] theorem satisfies_toModalFormula_iff (R : SetRel W W) (V : K → Set W) (w : W)
    (φ : UnaryModalFormula Λ K) :
    φ.toModalFormula.Satisfies R V w ↔ φ.SatisfiesWith PosModalOp.sem R V w := by
  rw [ModalFormula.satisfies_iff, satisfiesWith_iff, truthSet_toModalFormula]

end UnaryModalFormula

namespace SetRel

variable {Λ : Set PosModalOp} {K : Type u} {W₁ : Type w₁} {W₂ : Type w₂}
variable {R₁ : SetRel W₁ W₁} {V₁ : K → Set W₁} {R₂ : SetRel W₂ W₂} {V₂ : K → Set W₂} {f : W₁ → W₂}

/-- Preimage of any positive modal truth set along a bounded morphism equals the source truth set.
-/
theorem IsBoundedMorphism.preimage_truthSetWith_pos (hf : R₁.IsBoundedMorphism V₁ R₂ V₂ f)
    (φ : UnaryModalFormula Λ K) :
    f ⁻¹' φ.truthSetWith PosModalOp.sem R₂ V₂ = φ.truthSetWith PosModalOp.sem R₁ V₁ :=
  UnaryModalFormula.preimage_truthSetWith_of_opSem hf.val_iff
    (fun o _ X ↦ PosModalOp.preimage_sem_of_isBoundedMorphism hf o X) φ

/-- Every bounded morphism preserves and reflects positive modal satisfaction. -/
theorem IsBoundedMorphism.satisfiesWith_pos_iff (hf : R₁.IsBoundedMorphism V₁ R₂ V₂ f)
    (w : W₁) (φ : UnaryModalFormula Λ K) :
    φ.SatisfiesWith PosModalOp.sem R₁ V₁ w ↔ φ.SatisfiesWith PosModalOp.sem R₂ V₂ (f w) :=
  (UnaryModalFormula.satisfiesWith_iff_of_opSem hf.val_iff
    (fun o _ X ↦ PosModalOp.preimage_sem_of_isBoundedMorphism hf o X) w φ).symm

/-- Every bounded morphism induces $\mathcal{L}_\Lambda$-logical equivalence for positive modal
fragments $\Lambda \subseteq \{\Box, \Diamond\}$. -/
theorem IsBoundedMorphism.logEquivWith_pos (Λ : Set PosModalOp)
    (hf : R₁.IsBoundedMorphism V₁ R₂ V₂ f) (w : W₁) :
    UnaryModalFormula.LogEquivWith Λ PosModalOp.sem R₁ V₁ w PosModalOp.sem R₂ V₂ (f w) :=
  IsBoundedMorphism.satisfiesWith_pos_iff hf w

end SetRel

namespace Digraph

variable {Λ : Set PosModalOp} {K : Type u} {W : Type w} {W₁ : Type w₁} {W₂ : Type w₂}

/-- Directed-graph satisfaction of `φ.toModalFormula` coincides with positive operator-family
satisfaction. -/
@[grind =] theorem satisfies_toModalFormula_iff (G : Digraph W) (V : K → Set W) (w : W)
    (φ : UnaryModalFormula Λ K) :
    G.Satisfies V w φ.toModalFormula ↔ SatisfiesWith PosModalOp.sem G V w φ :=
  UnaryModalFormula.satisfies_toModalFormula_iff G.toSetRel V w φ

/-- Every directed-graph bounded morphism preserves and reflects positive modal satisfaction. -/
theorem IsBoundedMorphism.satisfiesWith_pos_iff {G₁ : Digraph W₁} {V₁ : K → Set W₁}
    {G₂ : Digraph W₂} {V₂ : K → Set W₂} {f : W₁ → W₂}
    (hf : G₁.IsBoundedMorphism V₁ G₂ V₂ f) (w : W₁) (φ : UnaryModalFormula Λ K) :
    SatisfiesWith PosModalOp.sem G₁ V₁ w φ ↔ SatisfiesWith PosModalOp.sem G₂ V₂ (f w) φ :=
  PaperLib.SetRel.IsBoundedMorphism.satisfiesWith_pos_iff hf w φ

end Digraph

namespace UnaryModalFormula

variable {Λ : Set PosModalOp} {K : Type u} {W₁ : Type w₁} {W₂ : Type w₂}

@[simp, grind =] theorem satisfiesWith_pos_disjUnion_inl (R₁ : SetRel W₁ W₁) (V₁ : K → Set W₁)
    (R₂ : SetRel W₂ W₂) (V₂ : K → Set W₂) (w : W₁) (φ : UnaryModalFormula Λ K) :
    φ.SatisfiesWith PosModalOp.sem (R₁.disjUnion R₂) (SetRel.disjUnionVal V₁ V₂) (Sum.inl w) ↔
      φ.SatisfiesWith PosModalOp.sem R₁ V₁ w :=
  (PaperLib.SetRel.IsBoundedMorphism.satisfiesWith_pos_iff
    (SetRel.isBoundedMorphism_inl R₁ V₁ R₂ V₂) w φ).symm

@[simp, grind =] theorem satisfiesWith_pos_disjUnion_inr (R₁ : SetRel W₁ W₁) (V₁ : K → Set W₁)
    (R₂ : SetRel W₂ W₂) (V₂ : K → Set W₂) (w : W₂) (φ : UnaryModalFormula Λ K) :
    φ.SatisfiesWith PosModalOp.sem (R₁.disjUnion R₂) (SetRel.disjUnionVal V₁ V₂) (Sum.inr w) ↔
      φ.SatisfiesWith PosModalOp.sem R₂ V₂ w :=
  (PaperLib.SetRel.IsBoundedMorphism.satisfiesWith_pos_iff
    (SetRel.isBoundedMorphism_inr R₁ V₁ R₂ V₂) w φ).symm

/-- Left disjoint-union injection induces positive $\mathcal{L}_\Lambda$-logical equivalence. -/
theorem logEquivWith_pos_disjUnion_inl (Λ : Set PosModalOp) (R₁ : SetRel W₁ W₁) (V₁ : K → Set W₁)
    (R₂ : SetRel W₂ W₂) (V₂ : K → Set W₂) (w : W₁) :
    LogEquivWith Λ PosModalOp.sem R₁ V₁ w PosModalOp.sem (R₁.disjUnion R₂)
      (SetRel.disjUnionVal V₁ V₂) (Sum.inl w) :=
  PaperLib.SetRel.IsBoundedMorphism.logEquivWith_pos Λ (SetRel.isBoundedMorphism_inl R₁ V₁ R₂ V₂) w

/-- Right disjoint-union injection induces positive $\mathcal{L}_\Lambda$-logical equivalence. -/
theorem logEquivWith_pos_disjUnion_inr (Λ : Set PosModalOp) (R₁ : SetRel W₁ W₁) (V₁ : K → Set W₁)
    (R₂ : SetRel W₂ W₂) (V₂ : K → Set W₂) (w : W₂) :
    LogEquivWith Λ PosModalOp.sem R₂ V₂ w PosModalOp.sem (R₁.disjUnion R₂)
      (SetRel.disjUnionVal V₁ V₂) (Sum.inr w) :=
  PaperLib.SetRel.IsBoundedMorphism.logEquivWith_pos Λ (SetRel.isBoundedMorphism_inr R₁ V₁ R₂ V₂) w

end UnaryModalFormula

end PositiveModalSpecialization

section NonInterdefinabilityAndWitnesses

universe u

namespace UnaryModalFormula

variable {K : Type u}

private lemma satisfiesWith_imp_of_var_of_modal {O : Type*} {Λ : Set O} {W : Type*}
    (opSem : O → SetRel W W → Set W → Set W) (R : SetRel W W) (V : K → Set W) {w₁ w₂ : W}
    (hvar : ∀ k : K, w₁ ∈ V k → w₂ ∈ V k)
    (hmod : ∀ (o : O) (ho : o ∈ Λ) (ψ : UnaryModalFormula Λ K),
      (ψ.SatisfiesWith opSem R V w₁ → ψ.SatisfiesWith opSem R V w₂) →
      (modal o ho ψ).SatisfiesWith opSem R V w₁ → (modal o ho ψ).SatisfiesWith opSem R V w₂)
    (φ : UnaryModalFormula Λ K) :
    φ.SatisfiesWith opSem R V w₁ → φ.SatisfiesWith opSem R V w₂ := by
  induction φ with
  | var k => exact hvar k
  | top => exact fun _ ↦ trivial
  | bot => exact False.elim
  | and _ _ ih₁ ih₂ => exact fun ⟨h₁, h₂⟩ ↦ ⟨ih₁ h₁, ih₂ h₂⟩
  | or _ _ ih₁ ih₂ => exact fun h ↦ h.elim (fun h₁ ↦ Or.inl (ih₁ h₁)) (fun h₂ ↦ Or.inr (ih₂ h₂))
  | modal o ho ψ ih => exact hmod o ho ψ ih

private def twoWorldRel : SetRel Bool Bool := {(true, true), (true, false)}

private lemma satisfiesWith_dia_only_mono
    (φ : UnaryModalFormula ({PosModalOp.dia} : Set PosModalOp) K) :
    φ.SatisfiesWith PosModalOp.sem twoWorldRel (fun _ ↦ {true}) false →
      φ.SatisfiesWith PosModalOp.sem twoWorldRel (fun _ ↦ {true}) true :=
  satisfiesWith_imp_of_var_of_modal PosModalOp.sem twoWorldRel (fun _ ↦ {true})
    (fun _ h ↦ False.elim (Bool.noConfusion (Set.mem_singleton_iff.mp h)))
    (fun o ho _ _ ↦ by
      rcases Set.mem_singleton_iff.mp ho with rfl; rintro ⟨_, hv, _⟩
      rcases hv with h | h <;> exact False.elim (Bool.noConfusion (Prod.mk.inj h).1)) φ

private lemma satisfiesWith_box_only_antimono
    (φ : UnaryModalFormula ({PosModalOp.box} : Set PosModalOp) K) :
    φ.SatisfiesWith PosModalOp.sem twoWorldRel (fun _ ↦ {false}) true →
      φ.SatisfiesWith PosModalOp.sem twoWorldRel (fun _ ↦ {false}) false :=
  satisfiesWith_imp_of_var_of_modal PosModalOp.sem twoWorldRel (fun _ ↦ {false})
    (fun _ h ↦ False.elim (Bool.noConfusion (Set.mem_singleton_iff.mp h)))
    (fun o ho _ _ ↦ by
      rcases Set.mem_singleton_iff.mp ho with rfl; rintro _ _ hv
      rcases hv with h | h <;> exact False.elim (Bool.noConfusion (Prod.mk.inj h).1)) φ

/-- Without classical negation, $\Box p_k$ is not definable in $\mathcal{L}_{\{\Diamond\}}$:
there is a 2-world structure where no $\mathcal{L}_{\{\Diamond\}}$-formula agrees with $\Box p_k$.
-/
theorem exists_nontrivial_not_dia_only_equiv_box (k : K) :
    ∃ (W : Type) (_ : Nontrivial W) (R : SetRel W W) (V : K → Set W),
      ∀ φ : UnaryModalFormula ({PosModalOp.dia} : Set PosModalOp) K,
        ¬ ∀ w : W,
          φ.SatisfiesWith PosModalOp.sem R V w ↔ (ModalFormula.box (.var k)).Satisfies R V w := by
  refine ⟨Bool, inferInstance, twoWorldRel, fun _ ↦ {true}, fun φ h ↦ ?_⟩
  have hfalse : (ModalFormula.box (.var k)).Satisfies twoWorldRel (fun _ ↦ {true}) false := by
    intro v hv; rcases hv with h' | h' <;> exact False.elim (Bool.noConfusion (Prod.mk.inj h').1)
  have htrue : ¬ (ModalFormula.box (.var k)).Satisfies twoWorldRel (fun _ ↦ {true}) true :=
    fun hall ↦ Bool.noConfusion (Set.mem_singleton_iff.mp (hall false (Or.inr rfl)))
  exact htrue ((h true).mp (satisfiesWith_dia_only_mono φ ((h false).mpr hfalse)))

/-- Without classical negation, no formula of $\mathcal{L}_{\{\Diamond\}}$ is globally
Kripke-equivalent to $\Box p_k$. -/
theorem not_exists_dia_only_equiv_box (k : K) :
    ¬ ∃ φ : UnaryModalFormula ({PosModalOp.dia} : Set PosModalOp) K,
      ∀ (W : Type) (R : SetRel W W) (V : K → Set W) (w : W),
        φ.SatisfiesWith PosModalOp.sem R V w ↔ (ModalFormula.box (.var k)).Satisfies R V w := by
  rintro ⟨φ, hφ⟩; obtain ⟨W, _, R, V, hRV⟩ := exists_nontrivial_not_dia_only_equiv_box k
  exact hRV φ (hφ W R V)

/-- Without classical negation, $\Diamond p_k$ is not definable in $\mathcal{L}_{\{\Box\}}$:
there is a 2-world structure where no $\mathcal{L}_{\{\Box\}}$-formula agrees with $\Diamond p_k$.
-/
theorem exists_nontrivial_not_box_only_equiv_dia (k : K) :
    ∃ (W : Type) (_ : Nontrivial W) (R : SetRel W W) (V : K → Set W),
      ∀ φ : UnaryModalFormula ({PosModalOp.box} : Set PosModalOp) K,
        ¬ ∀ w : W,
          φ.SatisfiesWith PosModalOp.sem R V w ↔ (ModalFormula.dia (.var k)).Satisfies R V w := by
  refine ⟨Bool, inferInstance, twoWorldRel, fun _ ↦ {false}, fun φ h ↦ ?_⟩
  have htrue : (ModalFormula.dia (.var k)).Satisfies twoWorldRel (fun _ ↦ {false}) true :=
    ⟨false, Or.inr rfl, rfl⟩
  have hfalse : ¬ (ModalFormula.dia (.var k)).Satisfies twoWorldRel (fun _ ↦ {false}) false := by
    rintro ⟨v, hv, _⟩
    rcases hv with h' | h' <;> exact False.elim (Bool.noConfusion (Prod.mk.inj h').1)
  exact hfalse ((h false).mp (satisfiesWith_box_only_antimono φ ((h true).mpr htrue)))

/-- Without classical negation, no formula of $\mathcal{L}_{\{\Box\}}$ is globally
Kripke-equivalent to $\Diamond p_k$. -/
theorem not_exists_box_only_equiv_dia (k : K) :
    ¬ ∃ φ : UnaryModalFormula ({PosModalOp.box} : Set PosModalOp) K,
      ∀ (W : Type) (R : SetRel W W) (V : K → Set W) (w : W),
        φ.SatisfiesWith PosModalOp.sem R V w ↔ (ModalFormula.dia (.var k)).Satisfies R V w := by
  rintro ⟨φ, hφ⟩; obtain ⟨W, _, R, V, hRV⟩ := exists_nontrivial_not_box_only_equiv_dia k
  exact hRV φ (hφ W R V)

/-- Non-vacuity witness for `UnaryModalFormula.SatisfiesWith` on `ℤ` with a nonempty relation. -/
theorem exists_nontrivial_satisfiesWith :
    ∃ (W : Type) (_ : Nontrivial W) (R : SetRel W W) (V : ℕ → Set W) (w : W)
      (φ : UnaryModalFormula ({PosModalOp.dia} : Set PosModalOp) ℕ),
      φ.SatisfiesWith PosModalOp.sem R V w := by
  refine ⟨ℤ, ⟨⟨0, 1, Int.zero_ne_one⟩⟩, {p | p.2 = p.1 + 1}, fun _ ↦ {z | 0 < z}, 0,
    .modal .dia (Set.mem_singleton _) (.var 0), ⟨1, rfl, ?_⟩⟩
  simp only [truthSetWith, Set.mem_ofPred_eq]; omega

/-- Non-tautology witness for `UnaryModalFormula.SatisfiesWith` on `ℤ`. -/
theorem exists_nontrivial_not_satisfiesWith :
    ∃ (W : Type) (_ : Nontrivial W) (R : SetRel W W) (V : ℕ → Set W) (w : W)
      (φ : UnaryModalFormula ({PosModalOp.box} : Set PosModalOp) ℕ),
      ¬ φ.SatisfiesWith PosModalOp.sem R V w := by
  refine ⟨ℤ, ⟨⟨0, 1, Int.zero_ne_one⟩⟩, {p | p.2 = p.1 + 1}, fun _ ↦ {z | z < 0}, 0,
    .modal .box (Set.mem_singleton _) (.var 0), fun h ↦ ?_⟩
  have h1 := h 1 rfl; simp only [truthSetWith, Set.mem_ofPred_eq] at h1; omega

/-- Non-vacuity witness for `UnaryModalFormula.LogEquivWith` with distinct worlds. -/
theorem exists_nontrivial_logEquivWith :
    ∃ (W : Type) (_ : Nontrivial W) (R : SetRel W W) (V : ℕ → Set W) (w v : W) (_ : w ≠ v),
      LogEquivWith (Set.univ : Set PosModalOp) PosModalOp.sem R V w PosModalOp.sem R V v := by
  obtain ⟨W, hnt, R, V, _, f, hne, hf⟩ := SetRel.exists_nontrivial_isBoundedMorphism
  have hex : ∃ w : W, w ≠ f w := by
    by_contra h; push Not at h; exact hne (funext fun w ↦ (h w).symm)
  obtain ⟨w, hw⟩ := hex
  exact ⟨W, hnt, R, V, w, f w, hw, PaperLib.SetRel.IsBoundedMorphism.logEquivWith_pos Set.univ hf w⟩

/-- Non-tautology witness for `UnaryModalFormula.LogEquivWith` on `ℤ`. -/
theorem exists_nontrivial_not_logEquivWith :
    ∃ (W : Type) (_ : Nontrivial W) (R : SetRel W W) (V : ℕ → Set W) (w v : W),
      ¬ LogEquivWith (Set.univ : Set PosModalOp) PosModalOp.sem R V w PosModalOp.sem R V v := by
  refine ⟨ℤ, ⟨⟨0, 1, Int.zero_ne_one⟩⟩, ∅, fun _ ↦ {z | 0 < z}, 0, 1, fun h ↦ ?_⟩
  have hsat := (h (.var 0)).mpr (show (0 : ℤ) < 1 by omega)
  simp only [satisfiesWith_var, Set.mem_ofPred_eq] at hsat; omega

/-- Non-vacuity witness for `UnaryModalFormula.SubsumesWith` with distinct worlds. -/
theorem exists_nontrivial_subsumesWith :
    ∃ (W : Type) (_ : Nontrivial W) (R : SetRel W W) (V : ℕ → Set W) (w v : W) (_ : w ≠ v),
      SubsumesWith (Set.univ : Set PosModalOp) PosModalOp.sem R V w PosModalOp.sem R V v := by
  obtain ⟨W, hnt, R, V, w, v, hne, heq⟩ := exists_nontrivial_logEquivWith
  exact ⟨W, hnt, R, V, w, v, hne, (logEquivWith_iff_subsumesWith_and.mp heq).1⟩

/-- Non-tautology witness for `UnaryModalFormula.SubsumesWith` on `ℤ`. -/
theorem exists_nontrivial_not_subsumesWith :
    ∃ (W : Type) (_ : Nontrivial W) (R : SetRel W W) (V : ℕ → Set W) (w v : W),
      ¬ SubsumesWith (Set.univ : Set PosModalOp) PosModalOp.sem R V w PosModalOp.sem R V v := by
  refine ⟨ℤ, ⟨⟨0, 1, Int.zero_ne_one⟩⟩, ∅, fun _ ↦ {z | 0 < z}, 1, 0, fun h ↦ ?_⟩
  have hsat := h (.var 0) (show (0 : ℤ) < 1 by omega)
  simp only [satisfiesWith_var, Set.mem_ofPred_eq] at hsat; omega

end UnaryModalFormula

namespace Digraph

/-- Non-vacuity witness for `Digraph.SatisfiesWith` on a nontrivial carrier. -/
theorem exists_nontrivial_satisfiesWith :
    ∃ (W : Type) (_ : Nontrivial W) (G : Digraph W) (V : ℕ → Set W) (w : W)
      (φ : UnaryModalFormula ({PosModalOp.dia} : Set PosModalOp) ℕ),
      SatisfiesWith PosModalOp.sem G V w φ := by
  obtain ⟨W, hnt, R, V, w, φ, hsat⟩ := UnaryModalFormula.exists_nontrivial_satisfiesWith
  exact ⟨W, hnt, ⟨fun x y ↦ (x, y) ∈ R⟩, V, w, φ, hsat⟩

/-- Non-tautology witness for `Digraph.SatisfiesWith` on a nontrivial carrier. -/
theorem exists_nontrivial_not_satisfiesWith :
    ∃ (W : Type) (_ : Nontrivial W) (G : Digraph W) (V : ℕ → Set W) (w : W)
      (φ : UnaryModalFormula ({PosModalOp.box} : Set PosModalOp) ℕ),
      ¬ SatisfiesWith PosModalOp.sem G V w φ := by
  obtain ⟨W, hnt, R, V, w, φ, hnot⟩ := UnaryModalFormula.exists_nontrivial_not_satisfiesWith
  exact ⟨W, hnt, ⟨fun x y ↦ (x, y) ∈ R⟩, V, w, φ, hnot⟩

end Digraph

end NonInterdefinabilityAndWitnesses

end PaperLib
