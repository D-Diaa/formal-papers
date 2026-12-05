/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.ExpNonsingular
public import PaperLib.Analysis.AnalyticOMinimality.RexpCarrier

/-!
# The $T_{\exp} \to T_{\mathrm{rexp}}$ Reduct and Global Exponential Operations

Constructs the reduct wrapper `Real.ExpToRexp M` interpreting `realExpansion rexpFunctionFamily` on
any model `M` of `realExpansionTheory expFunctionFamily`, upgrades any `L_exp`-embedding to an
`L_rexp`-elementary embedding via model completeness of `ℝ_rexp`, transfers the global exponential
and logarithm identities, and proves the `Real.expPolyTerm` to `MvPolynomial.eval` bridge.

## Main declarations

* `Real.ExpToRexp`, `Real.instStructureExpToRexp`, `Real.instModelExpToRexp`.
* `Real.expToRexpEmb`, `Real.rexpElemEmbOfExpEmb`.
* `Real.expOp`, `Real.logOp`, `Real.realize_expPolyTerm_carrier`.
-/

open FirstOrder FirstOrder.Language

namespace Real

private noncomputable abbrev Le := realExpansion expFunctionFamily

private noncomputable abbrev Lr := realExpansion rexpFunctionFamily

@[expose] public section

/-- Reduct wrapper viewing any `L_exp`-structure `M` as an `L_rexp`-structure via the restricted
exponential on `[-1, 1]`. -/
structure ExpToRexp (M : Type*) where
  /-- Underlying element of the `L_exp`-structure `M`. -/
  val : M

/-- Extensionality for `ExpToRexp`. -/
@[ext] lemma ExpToRexp.ext {M : Type*} {x y : ExpToRexp M} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

/-- Restricted exponential on an `L_exp`-structure `M` (matching `rexpUnaryFun` on `ℝ`). -/
noncomputable def expToRexpUnaryFun {M : Type*}
    [(realExpansion expFunctionFamily).Structure M] (a : M) : M :=
  let mNeg1 : M := Structure.funMap (L := realExpansion expFunctionFamily)
    (RealExpansionFunc.constSym (-1) : (realExpansion expFunctionFamily).Functions 0) Fin.elim0
  let mPos1 : M := Structure.funMap (L := realExpansion expFunctionFamily)
    (RealExpansionFunc.constSym 1 : (realExpansion expFunctionFamily).Functions 0) Fin.elim0
  let mZero : M := Structure.funMap (L := realExpansion expFunctionFamily)
    (RealExpansionFunc.constSym 0 : (realExpansion expFunctionFamily).Functions 0) Fin.elim0
  let inCube : Prop :=
    Structure.RelMap (L := realExpansion expFunctionFamily)
      (RealExpansionRel.leSym : (realExpansion expFunctionFamily).Relations 2) ![mNeg1, a] ∧
    Structure.RelMap (L := realExpansion expFunctionFamily)
      (RealExpansionRel.leSym : (realExpansion expFunctionFamily).Relations 2) ![a, mPos1]
  @ite _ inCube (Classical.propDecidable inCube)
    (Structure.funMap (L := realExpansion expFunctionFamily)
      (RealExpansionFunc.familySym expUnaryFun expUnaryFun_mem_expFunctionFamily :
        (realExpansion expFunctionFamily).Functions 1) ![a])
    mZero

/-- Induced `realExpansion rexpFunctionFamily`-structure on `ExpToRexp M`. -/
noncomputable instance instStructureExpToRexp (M : Type*)
    [(realExpansion expFunctionFamily).Structure M] :
    (realExpansion rexpFunctionFamily).Structure (ExpToRexp M) where
  funMap {n} s x :=
    match n, s, x with
    | 0, .constSym r, _ => ⟨Structure.funMap (L := realExpansion expFunctionFamily)
        (RealExpansionFunc.constSym r : (realExpansion expFunctionFamily).Functions 0) Fin.elim0⟩
    | 2, .addSym, x => ⟨Structure.funMap (L := realExpansion expFunctionFamily)
        (RealExpansionFunc.addSym : (realExpansion expFunctionFamily).Functions 2)
        (fun i ↦ (x i).val)⟩
    | 2, .mulSym, x => ⟨Structure.funMap (L := realExpansion expFunctionFamily)
        (RealExpansionFunc.mulSym : (realExpansion expFunctionFamily).Functions 2)
        (fun i ↦ (x i).val)⟩
    | 1, .familySym _ _, x => ⟨expToRexpUnaryFun (x 0).val⟩
    | 0, .familySym _ hf, _ => False.elim hf
    | _ + 2, .familySym _ hf, _ => False.elim hf
  RelMap {n} r x :=
    match n, r, x with
    | 2, .leSym, x => Structure.RelMap (L := realExpansion expFunctionFamily)
        (RealExpansionRel.leSym : (realExpansion expFunctionFamily).Relations 2)
        (fun i ↦ (x i).val)

end

private noncomputable def rexpTermGraph {α β : Type*} :
    Lr.Term β → ∀ {n : ℕ}, (β → α ⊕ Fin n) →
      Le.Term (α ⊕ Fin n) → Le.BoundedFormula α n
  | .var b, _, ρ, w => (Term.var (ρ b)).bdEqual w
  | .func (l := 0) (.constSym r) _, _, _, w => (reConstTerm expFunctionFamily r).bdEqual w
  | .func (l := 2) .addSym ts, n, ρ, w =>
    let lift2 : α ⊕ Fin n → α ⊕ Fin (n + 2) := Sum.map id (Fin.castAdd 2)
    let y0 : Le.Term (α ⊕ Fin (n + 2)) := Term.var (Sum.inr (Fin.castSucc (Fin.last n)))
    let y1 : Le.Term (α ⊕ Fin (n + 2)) := Term.var (Sum.inr (Fin.last (n + 1)))
    ((rexpTermGraph (ts 0) (lift2 ∘ ρ) y0 ⊓ rexpTermGraph (ts 1) (lift2 ∘ ρ) y1) ⊓
      (reAddTerm expFunctionFamily y0 y1).bdEqual (w.relabel lift2)).ex.ex
  | .func (l := 2) .mulSym ts, n, ρ, w =>
    let lift2 : α ⊕ Fin n → α ⊕ Fin (n + 2) := Sum.map id (Fin.castAdd 2)
    let y0 : Le.Term (α ⊕ Fin (n + 2)) := Term.var (Sum.inr (Fin.castSucc (Fin.last n)))
    let y1 : Le.Term (α ⊕ Fin (n + 2)) := Term.var (Sum.inr (Fin.last (n + 1)))
    ((rexpTermGraph (ts 0) (lift2 ∘ ρ) y0 ⊓ rexpTermGraph (ts 1) (lift2 ∘ ρ) y1) ⊓
      (reMulTerm expFunctionFamily y0 y1).bdEqual (w.relabel lift2)).ex.ex
  | .func (l := 1) (.familySym _ _) ts, n, ρ, w =>
    let lift1 : α ⊕ Fin n → α ⊕ Fin (n + 1) := Sum.map id Fin.castSucc
    let y : Le.Term (α ⊕ Fin (n + 1)) := Term.var (Sum.inr (Fin.last n))
    let inCube : Le.BoundedFormula α (n + 1) :=
      reLeForm expFunctionFamily (reConstTerm expFunctionFamily (-1)) y ⊓
        reLeForm expFunctionFamily y (reConstTerm expFunctionFamily 1)
    (rexpTermGraph (ts 0) (lift1 ∘ ρ) y ⊓
      ((inCube ⊓ (reExpAppTerm y).bdEqual (w.relabel lift1)) ⊔
        (∼inCube ⊓ (reConstTerm expFunctionFamily 0).bdEqual (w.relabel lift1)))).ex
  | .func (l := 0) (.familySym _ hf) _, _, _, _ => False.elim hf
  | .func (l := _ + 2) (.familySym _ hf) _, _, _, _ => False.elim hf

private lemma sumElim_snoc_castSucc {α M : Type*} {n : ℕ} (v : α → M) (xs : Fin n → M)
    (a : M) :
    Sum.elim v (Fin.snoc xs a) ∘ Sum.map id Fin.castSucc = Sum.elim v xs := by
  ext s; rcases s with i | j <;> simp

private lemma sumElim_snoc_snoc_castAdd {α M : Type*} {n : ℕ} (v : α → M) (xs : Fin n → M)
    (a b : M) :
    Sum.elim v (Fin.snoc (Fin.snoc xs a) b) ∘ Sum.map id (Fin.castAdd 2) = Sum.elim v xs := by
  ext s
  rcases s with i | j
  · simp
  · have h : Fin.castAdd 2 j = (Fin.castSucc j).castSucc := by ext; rfl
    simp [h]

private lemma realize_rexpTermGraph {M : Type*} [Le.Structure M] {α β : Type*} :
    ∀ (t : Lr.Term β) {n : ℕ} (ρ : β → α ⊕ Fin n) (w : Le.Term (α ⊕ Fin n))
      (v : α → M) (xs : Fin n → M),
      (rexpTermGraph t ρ w).Realize v xs ↔
        (t.realize (fun b ↦ ExpToRexp.mk (Sum.elim v xs (ρ b)))).val =
          w.realize (Sum.elim v xs)
  | .var b, _, ρ, w, v, xs => by
    simp [rexpTermGraph, Term.realize]
  | .func (l := 0) (.constSym r) ts, _, ρ, w, v, xs => by
    simp only [rexpTermGraph, BoundedFormula.realize_bdEqual, realize_reConstTerm, Term.realize]
    rfl
  | .func (l := 2) .addSym ts, n, ρ, w, v, xs => by
    simp only [rexpTermGraph, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      BoundedFormula.realize_bdEqual, realize_reAddTerm, Term.realize_var, Term.realize_relabel,
      Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc, sumElim_snoc_snoc_castAdd]
    let lift2 : α ⊕ Fin n → α ⊕ Fin (n + 2) := Sum.map id (Fin.castAdd 2)
    have ih0 := fun a b ↦ realize_rexpTermGraph (M := M) (ts 0) (lift2 ∘ ρ)
      (Term.var (Sum.inr (Fin.castSucc (Fin.last n)))) v (Fin.snoc (Fin.snoc xs a) b)
    have ih1 := fun a b ↦ realize_rexpTermGraph (M := M) (ts 1) (lift2 ∘ ρ)
      (Term.var (Sum.inr (Fin.last (n + 1)))) v (Fin.snoc (Fin.snoc xs a) b)
    have hcomp : ∀ (a b : M),
        (fun x ↦ ExpToRexp.mk (Sum.elim v (Fin.snoc (Fin.snoc xs a) b) ((lift2 ∘ ρ) x))) =
        (fun x ↦ ExpToRexp.mk (Sum.elim v xs (ρ x))) := fun a b ↦ by
      funext x
      exact congrArg ExpToRexp.mk (congrFun (sumElim_snoc_snoc_castAdd v xs a b) (ρ x))
    have hfun : (Term.func (RealExpansionFunc.addSym : Lr.Functions 2) ts).realize
          (fun b ↦ ExpToRexp.mk (Sum.elim v xs (ρ b))) =
        ⟨Structure.funMap (L := Le) (RealExpansionFunc.addSym : Le.Functions 2)
          ![(Term.realize (fun b ↦ ExpToRexp.mk (Sum.elim v xs (ρ b))) (ts 0)).val,
            (Term.realize (fun b ↦ ExpToRexp.mk (Sum.elim v xs (ρ b))) (ts 1)).val]⟩ := by
      apply ExpToRexp.ext
      change Structure.funMap (L := Le) (RealExpansionFunc.addSym : Le.Functions 2) _ = _
      congr 1; funext i; fin_cases i <;> rfl
    constructor
    · rintro ⟨a, b, ⟨h0, h1⟩, hadd⟩
      rw [ih0 a b, hcomp a b] at h0
      rw [ih1 a b, hcomp a b] at h1
      simp only [Term.realize_var, Sum.elim_inr, Fin.snoc_castSucc, Fin.snoc_last] at h0 h1
      rw [hfun, h0, h1]
      exact hadd
    · intro heq
      let a := (Term.realize (fun b ↦ ExpToRexp.mk (Sum.elim v xs (ρ b))) (ts 0)).val
      let b := (Term.realize (fun b ↦ ExpToRexp.mk (Sum.elim v xs (ρ b))) (ts 1)).val
      refine ⟨a, b, ⟨?_, ?_⟩, ?_⟩
      · rw [ih0 a b, hcomp a b]; simp [a]
      · rw [ih1 a b, hcomp a b]; simp [b]
      · rw [hfun] at heq; exact heq
  | .func (l := 2) .mulSym ts, n, ρ, w, v, xs => by
    simp only [rexpTermGraph, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      BoundedFormula.realize_bdEqual, realize_reMulTerm, Term.realize_var, Term.realize_relabel,
      Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc, sumElim_snoc_snoc_castAdd]
    let lift2 : α ⊕ Fin n → α ⊕ Fin (n + 2) := Sum.map id (Fin.castAdd 2)
    have ih0 := fun a b ↦ realize_rexpTermGraph (M := M) (ts 0) (lift2 ∘ ρ)
      (Term.var (Sum.inr (Fin.castSucc (Fin.last n)))) v (Fin.snoc (Fin.snoc xs a) b)
    have ih1 := fun a b ↦ realize_rexpTermGraph (M := M) (ts 1) (lift2 ∘ ρ)
      (Term.var (Sum.inr (Fin.last (n + 1)))) v (Fin.snoc (Fin.snoc xs a) b)
    have hcomp : ∀ (a b : M),
        (fun x ↦ ExpToRexp.mk (Sum.elim v (Fin.snoc (Fin.snoc xs a) b) ((lift2 ∘ ρ) x))) =
        (fun x ↦ ExpToRexp.mk (Sum.elim v xs (ρ x))) := fun a b ↦ by
      funext x
      exact congrArg ExpToRexp.mk (congrFun (sumElim_snoc_snoc_castAdd v xs a b) (ρ x))
    have hfun : (Term.func (RealExpansionFunc.mulSym : Lr.Functions 2) ts).realize
          (fun b ↦ ExpToRexp.mk (Sum.elim v xs (ρ b))) =
        ⟨Structure.funMap (L := Le) (RealExpansionFunc.mulSym : Le.Functions 2)
          ![(Term.realize (fun b ↦ ExpToRexp.mk (Sum.elim v xs (ρ b))) (ts 0)).val,
            (Term.realize (fun b ↦ ExpToRexp.mk (Sum.elim v xs (ρ b))) (ts 1)).val]⟩ := by
      apply ExpToRexp.ext
      change Structure.funMap (L := Le) (RealExpansionFunc.mulSym : Le.Functions 2) _ = _
      congr 1; funext i; fin_cases i <;> rfl
    constructor
    · rintro ⟨a, b, ⟨h0, h1⟩, hmul⟩
      rw [ih0 a b, hcomp a b] at h0
      rw [ih1 a b, hcomp a b] at h1
      simp only [Term.realize_var, Sum.elim_inr, Fin.snoc_castSucc, Fin.snoc_last] at h0 h1
      rw [hfun, h0, h1]
      exact hmul
    · intro heq
      let a := (Term.realize (fun b ↦ ExpToRexp.mk (Sum.elim v xs (ρ b))) (ts 0)).val
      let b := (Term.realize (fun b ↦ ExpToRexp.mk (Sum.elim v xs (ρ b))) (ts 1)).val
      refine ⟨a, b, ⟨?_, ?_⟩, ?_⟩
      · rw [ih0 a b, hcomp a b]; simp [a]
      · rw [ih1 a b, hcomp a b]; simp [b]
      · rw [hfun] at heq; exact heq
  | .func (l := 1) (.familySym _ hf) ts, n, ρ, w, v, xs => by
    simp only [rexpTermGraph, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      BoundedFormula.realize_sup, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
      realize_reLeForm, realize_reExpAppTerm, realize_reConstTerm, Term.realize_var,
      Term.realize_relabel, Sum.elim_inr, Fin.snoc_last, sumElim_snoc_castSucc]
    have ih := fun a ↦ realize_rexpTermGraph (M := M) (ts 0) (Sum.map id Fin.castSucc ∘ ρ)
      (Term.var (Sum.inr (Fin.last n))) v (Fin.snoc xs a)
    have hcomp : ∀ a : M,
        (fun x ↦ ExpToRexp.mk (Sum.elim v (Fin.snoc xs a) ((Sum.map id Fin.castSucc ∘ ρ) x))) =
        (fun x ↦ ExpToRexp.mk (Sum.elim v xs (ρ x))) := fun a ↦ by
      funext x
      exact congrArg ExpToRexp.mk (congrFun (sumElim_snoc_castSucc v xs a) (ρ x))
    let a0 : M := (Term.realize (fun b ↦ ExpToRexp.mk (Sum.elim v xs (ρ b))) (ts 0)).val
    have hval : ((Term.func (RealExpansionFunc.familySym _ hf : Lr.Functions 1) ts).realize
          (fun b ↦ ExpToRexp.mk (Sum.elim v xs (ρ b)))).val = expToRexpUnaryFun a0 := rfl
    rw [hval]
    constructor
    · rintro ⟨a, ha, hbr⟩
      rw [ih a, hcomp a] at ha
      simp only [Term.realize_var, Sum.elim_inr, Fin.snoc_last] at ha
      have ha_eq : a = a0 := ha.symm
      subst ha_eq
      dsimp only [expToRexpUnaryFun]
      rcases hbr with ⟨hin, hexp⟩ | ⟨hout, h0⟩
      · simp only [hin]; exact hexp
      · simp only [hout, ↓reduceIte]; exact h0
    · intro heq
      dsimp only [expToRexpUnaryFun] at heq
      refine ⟨a0, ?_, ?_⟩
      · rw [ih a0, hcomp a0]; simp [a0]
      · by_cases hin :
            Structure.RelMap (L := Le) (RealExpansionRel.leSym : Le.Relations 2)
              ![Structure.funMap (L := Le) (RealExpansionFunc.constSym (-1) : Le.Functions 0)
                Fin.elim0, a0] ∧
            Structure.RelMap (L := Le) (RealExpansionRel.leSym : Le.Relations 2)
              ![a0, Structure.funMap (L := Le) (RealExpansionFunc.constSym 1 : Le.Functions 0)
                Fin.elim0]
        · simp only [hin] at heq; exact Or.inl ⟨hin, heq⟩
        · simp only [hin, ↓reduceIte] at heq; exact Or.inr ⟨hin, heq⟩
  | .func (l := 0) (.familySym _ hf) _, _, _, _, _, _ => False.elim hf
  | .func (l := _ + 2) (.familySym _ hf) _, _, _, _, _, _ => False.elim hf

private noncomputable def rexpFormulaToExp {α : Type*} :
    ∀ {n : ℕ}, Lr.BoundedFormula α n → Le.BoundedFormula α n
  | _, .falsum => .falsum
  | n, .equal t₁ t₂ =>
    let lift2 : α ⊕ Fin n → α ⊕ Fin (n + 2) := Sum.map id (Fin.castAdd 2)
    let y0 : Le.Term (α ⊕ Fin (n + 2)) := Term.var (Sum.inr (Fin.castSucc (Fin.last n)))
    let y1 : Le.Term (α ⊕ Fin (n + 2)) := Term.var (Sum.inr (Fin.last (n + 1)))
    ((rexpTermGraph t₁ lift2 y0 ⊓ rexpTermGraph t₂ lift2 y1) ⊓ y0.bdEqual y1).ex.ex
  | n, .rel (l := 2) .leSym ts =>
    let lift2 : α ⊕ Fin n → α ⊕ Fin (n + 2) := Sum.map id (Fin.castAdd 2)
    let y0 : Le.Term (α ⊕ Fin (n + 2)) := Term.var (Sum.inr (Fin.castSucc (Fin.last n)))
    let y1 : Le.Term (α ⊕ Fin (n + 2)) := Term.var (Sum.inr (Fin.last (n + 1)))
    ((rexpTermGraph (ts 0) lift2 y0 ⊓ rexpTermGraph (ts 1) lift2 y1) ⊓
      reLeForm expFunctionFamily y0 y1).ex.ex
  | _, .imp φ ψ => rexpFormulaToExp φ ⟹ rexpFormulaToExp ψ
  | _, .all φ => (rexpFormulaToExp φ).all

private lemma realize_rexpFormulaToExp {M : Type*} [Le.Structure M] {α : Type*} :
    ∀ {n : ℕ} (φ : Lr.BoundedFormula α n) (v : α → M) (xs : Fin n → M),
      (rexpFormulaToExp φ).Realize v xs ↔
        φ.Realize (ExpToRexp.mk ∘ v) (ExpToRexp.mk ∘ xs)
  | _, .falsum, _, _ => Iff.rfl
  | n, .equal t₁ t₂, v, xs => by
    simp only [rexpFormulaToExp, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      BoundedFormula.realize_bdEqual, realize_rexpTermGraph, Term.realize_var, Sum.elim_inr,
      Fin.snoc_castSucc, Fin.snoc_last]
    have hcomp : ∀ (a b : M),
        (fun s ↦ ExpToRexp.mk (Sum.elim v (Fin.snoc (Fin.snoc xs a) b)
          (Sum.map id (Fin.castAdd 2) s))) =
        Sum.elim (ExpToRexp.mk ∘ v) (ExpToRexp.mk ∘ xs) := fun a b ↦ by
      ext s; rcases s with i | j
      · rfl
      · have h := congrFun (sumElim_snoc_snoc_castAdd v xs a b) (Sum.inr j)
        simpa using h
    constructor
    · rintro ⟨a, b, ⟨h1, h2⟩, hab⟩
      rw [hcomp a b] at h1 h2
      exact ExpToRexp.ext (h1.trans (hab.trans h2.symm))
    · intro heq
      let a := (t₁.realize (Sum.elim (ExpToRexp.mk ∘ v) (ExpToRexp.mk ∘ xs))).val
      refine ⟨a, a, ⟨?_, ?_⟩, rfl⟩
      · rw [hcomp a a]
      · rw [hcomp a a, ← heq]
  | n, .rel (l := 2) .leSym ts, v, xs => by
    simp only [rexpFormulaToExp, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      realize_rexpTermGraph, realize_reLeForm, Term.realize_var, Sum.elim_inr,
      Fin.snoc_castSucc, Fin.snoc_last]
    have hcomp : ∀ (a b : M),
        (fun s ↦ ExpToRexp.mk (Sum.elim v (Fin.snoc (Fin.snoc xs a) b)
          (Sum.map id (Fin.castAdd 2) s))) =
        Sum.elim (ExpToRexp.mk ∘ v) (ExpToRexp.mk ∘ xs) := fun a b ↦ by
      ext s; rcases s with i | j
      · rfl
      · have h := congrFun (sumElim_snoc_snoc_castAdd v xs a b) (Sum.inr j)
        simpa using h
    change (∃ a b, (_ ∧ _) ∧ _) ↔
      Structure.RelMap (L := Le) (RealExpansionRel.leSym : Le.Relations 2) _
    have hvec : (fun i : Fin 2 ↦
        (Term.realize (Sum.elim (ExpToRexp.mk ∘ v) (ExpToRexp.mk ∘ xs)) (ts i)).val) =
      ![(Term.realize (Sum.elim (ExpToRexp.mk ∘ v) (ExpToRexp.mk ∘ xs)) (ts 0)).val,
        (Term.realize (Sum.elim (ExpToRexp.mk ∘ v) (ExpToRexp.mk ∘ xs)) (ts 1)).val] := by
      ext i; fin_cases i <;> rfl
    rw [hvec]
    constructor
    · rintro ⟨a, b, ⟨h1, h2⟩, hle⟩
      rw [hcomp a b] at h1 h2
      rwa [h1, h2]
    · intro hle
      let a := (Term.realize (Sum.elim (ExpToRexp.mk ∘ v) (ExpToRexp.mk ∘ xs)) (ts 0)).val
      let b := (Term.realize (Sum.elim (ExpToRexp.mk ∘ v) (ExpToRexp.mk ∘ xs)) (ts 1)).val
      refine ⟨a, b, ⟨?_, ?_⟩, hle⟩
      · rw [hcomp a b]
      · rw [hcomp a b]
  | _, .imp φ ψ, v, xs => by
    simp only [rexpFormulaToExp, BoundedFormula.realize_imp,
      realize_rexpFormulaToExp φ, realize_rexpFormulaToExp ψ]
  | _, .all φ, v, xs => by
    simp only [rexpFormulaToExp, BoundedFormula.realize_all]
    constructor
    · intro h a
      have h' := (realize_rexpFormulaToExp φ v (Fin.snoc xs a.val)).mp (h a.val)
      have hsnoc : ExpToRexp.mk ∘ Fin.snoc xs a.val = Fin.snoc (ExpToRexp.mk ∘ xs) a := by
        ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
      rwa [hsnoc] at h'
    · intro h a
      have h' := h (ExpToRexp.mk a)
      have hsnoc : ExpToRexp.mk ∘ Fin.snoc xs a =
          Fin.snoc (ExpToRexp.mk ∘ xs) (ExpToRexp.mk a) := by
        ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
      rw [← hsnoc] at h'
      exact (realize_rexpFormulaToExp φ v (Fin.snoc xs a)).mpr h'

private noncomputable def expToRexpRealEquiv : ℝ ≃[Lr] ExpToRexp ℝ where
  toFun := ExpToRexp.mk
  invFun := ExpToRexp.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_fun' {n} f x := by
    cases f with
    | constSym r => rfl
    | addSym => rfl
    | mulSym => rfl
    | familySym g hg =>
      rcases n with _ | _ | n
      · exact False.elim hg
      · have hg' : g = rexpUnaryFun := hg
        subst hg'
        ext
        change rexpUnaryFun x = expToRexpUnaryFun (x 0)
        dsimp only [expToRexpUnaryFun]
        split_ifs with hx
        · exact rexpUnaryFun_of_mem_Icc hx
        · exact rexpUnaryFun_of_notMem_Icc hx
      · exact False.elim hg
  map_rel' {n} r x := by cases r; exact Iff.rfl

@[expose] public section

/-- Every model `M` of `realExpansionTheory expFunctionFamily` gives a model `ExpToRexp M` of
`realExpansionTheory rexpFunctionFamily`. -/
instance instModelExpToRexp (M : Type*)
    [(realExpansion expFunctionFamily).Structure M]
    [M ⊨ realExpansionTheory expFunctionFamily] :
    ExpToRexp M ⊨ realExpansionTheory rexpFunctionFamily := by
  rw [Theory.model_iff]
  intro σ hσ
  have hreal_exp : ℝ ⊨ rexpFormulaToExp σ := by
    rw [Sentence.Realize, Formula.Realize, realize_rexpFormulaToExp]
    have hcomp1 : ∀ f : Empty → ℝ, ExpToRexp.mk ∘ f = (default : Empty → ExpToRexp ℝ) :=
      fun _ ↦ Subsingleton.elim _ _
    have hcomp2 : ∀ f : Fin 0 → ℝ, ExpToRexp.mk ∘ f = (default : Fin 0 → ExpToRexp ℝ) :=
      fun _ ↦ Subsingleton.elim _ _
    rw [hcomp1, hcomp2]
    exact (expToRexpRealEquiv.toElementaryEmbedding.elementarilyEquivalent.realize_sentence σ).mp
      hσ
  have hM_exp : M ⊨ rexpFormulaToExp σ :=
    Theory.realize_sentence_of_mem (realExpansionTheory expFunctionFamily) hreal_exp
  rw [Sentence.Realize, Formula.Realize, realize_rexpFormulaToExp] at hM_exp
  have hcomp1 : ∀ f : Empty → M, ExpToRexp.mk ∘ f = (default : Empty → ExpToRexp M) :=
    fun _ ↦ Subsingleton.elim _ _
  have hcomp2 : ∀ f : Fin 0 → M, ExpToRexp.mk ∘ f = (default : Fin 0 → ExpToRexp M) :=
    fun _ ↦ Subsingleton.elim _ _
  rw [hcomp1, hcomp2] at hM_exp
  exact hM_exp

/-- Any `L_exp`-embedding `f : M ↪[L_exp] N` induces an `L_rexp`-embedding
`ExpToRexp M ↪[L_rexp] ExpToRexp N`. -/
noncomputable def expToRexpEmb {M N : Type*}
    [(realExpansion expFunctionFamily).Structure M]
    [(realExpansion expFunctionFamily).Structure N]
    (f : M ↪[realExpansion expFunctionFamily] N) :
    ExpToRexp M ↪[realExpansion rexpFunctionFamily] ExpToRexp N where
  toFun x := ⟨f x.val⟩
  inj' x y h := ExpToRexp.ext (f.injective (congrArg ExpToRexp.val h))
  map_fun' {n} s x := by
    cases s with
    | constSym r => exact ExpToRexp.ext (emb_map_const f r)
    | addSym =>
      exact ExpToRexp.ext ((f.map_fun (RealExpansionFunc.addSym : Le.Functions 2)
        (fun i ↦ (x i).val)).trans rfl)
    | mulSym =>
      exact ExpToRexp.ext ((f.map_fun (RealExpansionFunc.mulSym : Le.Functions 2)
        (fun i ↦ (x i).val)).trans rfl)
    | familySym g hg =>
      rcases n with _ | _ | n
      · exact False.elim hg
      · ext
        change f (expToRexpUnaryFun (x 0).val) = expToRexpUnaryFun (f (x 0).val)
        dsimp only [expToRexpUnaryFun]
        have hNeg := emb_map_const f (-1)
        have hPos := emb_map_const f 1
        have hZero := emb_map_const f 0
        have hiff :
            (Structure.RelMap (L := Le) (RealExpansionRel.leSym : Le.Relations 2)
                ![Structure.funMap (L := Le) (RealExpansionFunc.constSym (-1) : Le.Functions 0)
                  Fin.elim0, (x 0).val] ∧
              Structure.RelMap (L := Le) (RealExpansionRel.leSym : Le.Relations 2)
                ![(x 0).val, Structure.funMap (L := Le)
                  (RealExpansionFunc.constSym 1 : Le.Functions 0) Fin.elim0]) ↔
            (Structure.RelMap (L := Le) (RealExpansionRel.leSym : Le.Relations 2)
                ![Structure.funMap (L := Le) (RealExpansionFunc.constSym (-1) : Le.Functions 0)
                  Fin.elim0, f (x 0).val] ∧
              Structure.RelMap (L := Le) (RealExpansionRel.leSym : Le.Relations 2)
                ![f (x 0).val, Structure.funMap (L := Le)
                  (RealExpansionFunc.constSym 1 : Le.Functions 0) Fin.elim0]) := by
          rw [← hNeg, ← hPos, emb_map_le f, emb_map_le f]
        split_ifs with hL hR hR
        · exact emb_map_family1 f expUnaryFun expUnaryFun_mem_expFunctionFamily (x 0).val
        · exact (hR (hiff.mp hL)).elim
        · exact (hL (hiff.mpr hR)).elim
        · exact hZero
      · exact False.elim hg
  map_rel' {n} r x := by
    cases r
    change Structure.RelMap (L := Le) (RealExpansionRel.leSym : Le.Relations 2)
      (f ∘ fun i ↦ (x i).val) ↔ _
    exact f.map_rel (RealExpansionRel.leSym : Le.Relations 2) _

/-- **Model-Completeness Upgrade**: any `L_exp`-embedding `f : M ↪[L_exp] N` between models of
`T_exp` upgrades to an `L_rexp`-elementary embedding `ExpToRexp M ↪ₑ[L_rexp] ExpToRexp N`. -/
noncomputable def rexpElemEmbOfExpEmb {M N : Type*}
    [(realExpansion expFunctionFamily).Structure M] [M ⊨ realExpansionTheory expFunctionFamily]
    [(realExpansion expFunctionFamily).Structure N] [N ⊨ realExpansionTheory expFunctionFamily]
    (f : M ↪[realExpansion expFunctionFamily] N) :
    ExpToRexp M ↪ₑ[realExpansion rexpFunctionFamily] ExpToRexp N :=
  let hM : Nonempty (ExpToRexp M) := ⟨(0 : RexpCarrier (ExpToRexp M)).val⟩
  let hN : Nonempty (ExpToRexp N) := ⟨(0 : RexpCarrier (ExpToRexp N)).val⟩
  @Theory.IsModelComplete.elementaryEmbeddingOfEmbedding _ _ isModelComplete_rexp
    (ExpToRexp M) (ExpToRexp N) _ _ hM hN _ _ (expToRexpEmb f)

/-- Underlying value of `rexpElemEmbOfExpEmb f`. -/
@[simp] lemma rexpElemEmbOfExpEmb_apply_val {M N : Type*}
    [(realExpansion expFunctionFamily).Structure M] [M ⊨ realExpansionTheory expFunctionFamily]
    [(realExpansion expFunctionFamily).Structure N] [N ⊨ realExpansionTheory expFunctionFamily]
    (f : M ↪[realExpansion expFunctionFamily] N) (x : ExpToRexp M) :
    (rexpElemEmbOfExpEmb f x).val = f x.val := rfl

/-- Global exponential operation on `RexpCarrier (ExpToRexp M)` for any `L_exp`-structure `M`. -/
noncomputable def expOp {M : Type*} [(realExpansion expFunctionFamily).Structure M]
    (x : RexpCarrier (ExpToRexp M)) : RexpCarrier (ExpToRexp M) :=
  ⟨⟨Structure.funMap (L := realExpansion expFunctionFamily)
    (RealExpansionFunc.familySym expUnaryFun expUnaryFun_mem_expFunctionFamily :
      (realExpansion expFunctionFamily).Functions 1) ![x.val.val]⟩⟩

end

section ExpOpProperties

variable {M : Type*} [(realExpansion expFunctionFamily).Structure M]
  [M ⊨ realExpansionTheory expFunctionFamily]

omit [M ⊨ realExpansionTheory expFunctionFamily] in
private lemma expOp_val_eq (x : RexpCarrier (ExpToRexp M)) :
    (expOp x).val.val = Structure.funMap (L := Le)
      (RealExpansionFunc.familySym expUnaryFun expUnaryFun_mem_expFunctionFamily : Le.Functions 1)
      ![x.val.val] := rfl

private lemma exp_add_val (x y : RexpCarrier (ExpToRexp M)) :
    (x + y).val.val = Structure.funMap (L := Le)
      (RealExpansionFunc.addSym : Le.Functions 2) ![x.val.val, y.val.val] := by
  rw [rc_add_val]
  change Structure.funMap (L := Le) RealExpansionFunc.addSym (fun i ↦ (![x.val, y.val] i).val) = _
  congr 1; funext i; fin_cases i <;> rfl

private lemma exp_mul_val (x y : RexpCarrier (ExpToRexp M)) :
    (x * y).val.val = Structure.funMap (L := Le)
      (RealExpansionFunc.mulSym : Le.Functions 2) ![x.val.val, y.val.val] := by
  rw [rc_mul_val]
  change Structure.funMap (L := Le) RealExpansionFunc.mulSym (fun i ↦ (![x.val, y.val] i).val) = _
  congr 1; funext i; fin_cases i <;> rfl

private lemma exp_const_val (r : ℝ) :
    (rexpRealHom (ExpToRexp M) r).val.val =
      Structure.funMap (L := Le) (RealExpansionFunc.constSym r : Le.Functions 0) Fin.elim0 := by
  rw [rexpRealHom_apply]; rfl

private lemma exp_le_val (x y : RexpCarrier (ExpToRexp M)) :
    x ≤ y ↔ Structure.RelMap (L := Le)
      (RealExpansionRel.leSym : Le.Relations 2) ![x.val.val, y.val.val] := by
  rw [rc_le_val]
  change Structure.RelMap (L := Le) RealExpansionRel.leSym (fun i ↦ (![x.val, y.val] i).val) ↔ _
  have h : (fun i : Fin 2 ↦ (![x.val, y.val] i).val) = ![x.val.val, y.val.val] := by
    funext i; fin_cases i <;> rfl
  rw [h]

private lemma exp_transfer_eq {k : ℕ} (t₁ t₂ : Le.Term (Fin k ⊕ Fin 0))
    (hreal : ∀ x : Fin k → ℝ, t₁.realize (Sum.elim x Fin.elim0) =
      t₂.realize (Sum.elim x Fin.elim0))
    (x : Fin k → M) :
    t₁.realize (Sum.elim x Fin.elim0) = t₂.realize (Sum.elim x Fin.elim0) := by
  have h := realize_realExpansionFormula_of_real (F := expFunctionFamily) (M := M)
    (t₁.bdEqual t₂) (fun z ↦ by
      simp only [Formula.Realize, BoundedFormula.realize_bdEqual]
      have h0 : ∀ f : Fin 0 → ℝ, Sum.elim z f = Sum.elim z Fin.elim0 := fun _ ↦ by
        congr 1; exact Subsingleton.elim _ _
      rw [h0]
      exact hreal z) x
  simp only [Formula.Realize, BoundedFormula.realize_bdEqual] at h
  have h0 : ∀ f : Fin 0 → M, Sum.elim x f = Sum.elim x Fin.elim0 := fun _ ↦ by
    congr 1; exact Subsingleton.elim _ _
  rwa [h0] at h

@[expose] public section

/-- `expOp (x + y) = expOp x * expOp y`. -/
@[simp] lemma expOp_add (x y : RexpCarrier (ExpToRexp M)) :
    expOp (x + y) = expOp x * expOp y := by
  let v0 : Le.Term (Fin 2 ⊕ Fin 0) := Term.var (Sum.inl 0)
  let v1 : Le.Term (Fin 2 ⊕ Fin 0) := Term.var (Sum.inl 1)
  have h := exp_transfer_eq (M := M)
    (reExpAppTerm (reAddTerm expFunctionFamily v0 v1))
    (reMulTerm expFunctionFamily (reExpAppTerm v0) (reExpAppTerm v1))
    (fun z ↦ by
      simp only [realize_reExpAppTerm, realize_reAddTerm, realize_reMulTerm,
        real_funMap_exp, real_funMap_add, real_funMap_mul, v0, v1, Term.realize_var, Sum.elim_inl]
      exact Real.exp_add (z 0) (z 1)) ![x.val.val, y.val.val]
  apply RexpCarrier.ext; apply ExpToRexp.ext
  simpa only [realize_reExpAppTerm, realize_reAddTerm, realize_reMulTerm, v0, v1, Term.realize_var,
    Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, ← exp_add_val,
    ← expOp_val_eq, ← exp_mul_val] using h

/-- `expOp 0 = 1`. -/
@[simp] lemma expOp_zero : expOp (0 : RexpCarrier (ExpToRexp M)) = 1 := by
  have h := exp_transfer_eq (M := M) (k := 0)
    (reExpAppTerm (reConstTerm expFunctionFamily 0)) (reConstTerm expFunctionFamily 1)
    (fun _ ↦ by simp [Real.exp_zero]) Fin.elim0
  apply RexpCarrier.ext; apply ExpToRexp.ext
  simpa only [realize_reExpAppTerm, realize_reConstTerm, ← exp_const_val, map_zero, map_one,
    ← expOp_val_eq] using h

/-- `0 < expOp x`. -/
lemma expOp_pos (x : RexpCarrier (ExpToRexp M)) : 0 < expOp x := by
  let v0 : Le.Term (Fin 1 ⊕ Fin 0) := Term.var (Sum.inl 0)
  have h := realize_realExpansionFormula_of_real (F := expFunctionFamily) (M := M)
    (reLtForm expFunctionFamily (reConstTerm expFunctionFamily 0) (reExpAppTerm v0))
    (fun z ↦ by
      simp only [Formula.Realize, realize_reLtForm, realize_reExpAppTerm, realize_reConstTerm,
        real_funMap_exp, real_funMap_const, real_relMap_le, v0, Term.realize_var, Sum.elim_inl]
      exact not_le.mpr (Real.exp_pos (z 0))) ![x.val.val]
  simp only [Formula.Realize, realize_reLtForm, realize_reExpAppTerm, realize_reConstTerm,
    v0, Term.realize_var, Sum.elim_inl, Matrix.cons_val_zero, ← exp_const_val, map_zero,
    ← expOp_val_eq, ← exp_le_val] at h
  exact not_le.mp h

/-- `expOp (-x) = (expOp x)⁻¹`. -/
@[simp] lemma expOp_neg (x : RexpCarrier (ExpToRexp M)) : expOp (-x) = (expOp x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← expOp_add, neg_add_cancel, expOp_zero])

/-- `expOp (x - y) = expOp x / expOp y`. -/
lemma expOp_sub (x y : RexpCarrier (ExpToRexp M)) : expOp (x - y) = expOp x / expOp y := by
  rw [sub_eq_add_neg, expOp_add, expOp_neg, div_eq_mul_inv]

/-- `1 + x ≤ expOp x` in `RexpCarrier (ExpToRexp M)`. -/
lemma one_add_le_expOp (x : RexpCarrier (ExpToRexp M)) : 1 + x ≤ expOp x := by
  let v0 : Le.Term (Fin 1 ⊕ Fin 0) := Term.var (Sum.inl 0)
  have h := realize_realExpansionFormula_of_real (F := expFunctionFamily) (M := M)
    (reLeForm expFunctionFamily (reAddTerm expFunctionFamily (reConstTerm expFunctionFamily 1) v0)
      (reExpAppTerm v0))
    (fun z ↦ by
      simp only [Formula.Realize, realize_reLeForm, realize_reAddTerm, realize_reExpAppTerm,
        realize_reConstTerm, real_funMap_add, real_funMap_exp, real_funMap_const, real_relMap_le,
        v0, Term.realize_var, Sum.elim_inl]
      linarith [Real.add_one_le_exp (z 0)]) ![x.val.val]
  simpa only [Formula.Realize, realize_reLeForm, realize_reAddTerm, realize_reExpAppTerm,
    realize_reConstTerm, v0, Term.realize_var, Sum.elim_inl, Matrix.cons_val_zero,
    ← exp_const_val, map_one, ← exp_add_val, ← expOp_val_eq, ← exp_le_val] using h

/-- `expOp` is strictly monotone. -/
lemma expOp_strictMono : StrictMono (expOp (M := M)) := by
  intro a b hab
  have hpos : 0 < b - a := sub_pos.mpr hab
  have h1 : 1 < expOp (b - a) := lt_of_lt_of_le (by linarith) (one_add_le_expOp (b - a))
  rw [expOp_sub, one_lt_div (expOp_pos a)] at h1
  exact h1

/-- `expOp` agrees with `rexpOp` on `[-1, 1]`. -/
lemma rexpOp_eq_expOp_of_mem_Icc {x : RexpCarrier (ExpToRexp M)}
    (hx1 : -1 ≤ x) (hx2 : x ≤ 1) : rexpOp x = expOp x := by
  apply RexpCarrier.ext; apply ExpToRexp.ext
  change expToRexpUnaryFun x.val.val = (expOp x).val.val
  dsimp only [expToRexpUnaryFun]
  have h1 : Structure.RelMap (L := Le) (RealExpansionRel.leSym : Le.Relations 2)
      ![Structure.funMap (L := Le) (RealExpansionFunc.constSym (-1) : Le.Functions 0) Fin.elim0,
        x.val.val] := by
    rw [← exp_const_val (M := M) (-1), ← exp_le_val, map_neg, map_one]
    exact hx1
  have h2 : Structure.RelMap (L := Le) (RealExpansionRel.leSym : Le.Relations 2)
      ![x.val.val, Structure.funMap (L := Le)
        (RealExpansionFunc.constSym 1 : Le.Functions 0) Fin.elim0] := by
    rw [← exp_const_val (M := M) 1, ← exp_le_val, map_one]
    exact hx2
  simp only [h1, h2, and_self, ↓reduceIte]
  rfl

/-- `expOp` commutes with `rexpRealHom`. -/
@[simp] lemma expOp_rexpRealHom (r : ℝ) :
    expOp (rexpRealHom (ExpToRexp M) r) = rexpRealHom (ExpToRexp M) (Real.exp r) := by
  have h := exp_transfer_eq (M := M) (k := 0)
    (reExpAppTerm (reConstTerm expFunctionFamily r))
    (reConstTerm expFunctionFamily (Real.exp r))
    (fun _ ↦ by simp) Fin.elim0
  apply RexpCarrier.ext; apply ExpToRexp.ext
  simpa only [realize_reExpAppTerm, realize_reConstTerm, ← exp_const_val,
    ← expOp_val_eq] using h

/-- `expOp` commutes with `rexpCarrierHom (expToRexpEmb f)` for any `L_exp`-embedding `f`. -/
@[simp] lemma rexpCarrierHom_expOp {N : Type*}
    [(realExpansion expFunctionFamily).Structure N] [N ⊨ realExpansionTheory expFunctionFamily]
    (f : M ↪[realExpansion expFunctionFamily] N) (x : RexpCarrier (ExpToRexp M)) :
    rexpCarrierHom (expToRexpEmb f) (expOp x) =
      expOp (rexpCarrierHom (expToRexpEmb f) x) := by
  apply RexpCarrier.ext; apply ExpToRexp.ext
  rw [rexpCarrierHom_apply_val, expOp_val_eq, rexpCarrierHom_apply_val]
  exact emb_map_family1 f expUnaryFun expUnaryFun_mem_expFunctionFamily x.val.val

/-- Surjectivity of `expOp` onto positive elements of `RexpCarrier (ExpToRexp M)`. -/
lemma exists_expOp_eq {y : RexpCarrier (ExpToRexp M)} (hy : 0 < y) :
    ∃ x : RexpCarrier (ExpToRexp M), expOp x = y := by
  let v0 : Le.Term (Fin 1 ⊕ Fin 1) := Term.var (Sum.inl 0)
  let x0 : Le.Term (Fin 1 ⊕ Fin 1) := Term.var (Sum.inr 0)
  let φ : Le.Formula (Fin 1) :=
    reLtForm expFunctionFamily (reConstTerm expFunctionFamily 0) (Term.var (Sum.inl 0)) ⟹
      ((reExpAppTerm x0).bdEqual v0).ex
  have h := realize_realExpansionFormula_of_real (F := expFunctionFamily) (M := M) φ (fun z ↦ by
    simp only [φ, Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_ex,
      BoundedFormula.realize_bdEqual, realize_reLtForm, realize_reExpAppTerm,
      realize_reConstTerm, real_funMap_exp, real_funMap_const, real_relMap_le,
      v0, x0, Term.realize_var, Sum.elim_inl, Sum.elim_inr]
    intro hz
    let r : ℝ := Real.log (z 0)
    have hs : ∀ f : Fin 0 → ℝ, Fin.snoc (α := fun _ ↦ ℝ) f r 0 = r := fun f ↦ by
      change Fin.snoc (α := fun _ ↦ ℝ) f r (Fin.last 0) = r
      exact Fin.snoc_last (α := fun _ ↦ ℝ) r f
    refine ⟨r, ?_⟩
    rw [hs]
    exact Real.exp_log (not_le.mp hz)) ![y.val.val]
  simp only [φ, Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_ex,
    BoundedFormula.realize_bdEqual, realize_reLtForm, realize_reExpAppTerm,
    realize_reConstTerm, v0, x0, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
    Matrix.cons_val_zero, ← exp_const_val, ← exp_le_val, map_zero] at h
  obtain ⟨x, hx⟩ := h (not_le.mpr hy)
  have hs : ∀ f : Fin 0 → M, Fin.snoc (α := fun _ ↦ M) f x 0 = x := fun f ↦ by
    change Fin.snoc (α := fun _ ↦ M) f x (Fin.last 0) = x
    exact Fin.snoc_last (α := fun _ ↦ M) x f
  rw [hs] at hx
  exact ⟨⟨⟨x⟩⟩, RexpCarrier.ext (ExpToRexp.ext hx)⟩

/-- Logarithm inverse to `expOp` on positive elements of `RexpCarrier (ExpToRexp M)`. -/
noncomputable def logOp (y : RexpCarrier (ExpToRexp M)) : RexpCarrier (ExpToRexp M) :=
  @dite _ (0 < y) (Classical.propDecidable _)
    (fun hy ↦ Classical.choose (exists_expOp_eq hy)) (fun _ ↦ 0)

/-- `expOp (logOp y) = y` for `0 < y`. -/
@[simp] lemma expOp_logOp {y : RexpCarrier (ExpToRexp M)} (hy : 0 < y) :
    expOp (logOp y) = y := by
  unfold logOp
  simp only [hy, ↓reduceDIte]
  exact Classical.choose_spec (exists_expOp_eq hy)

/-- `logOp (expOp x) = x`. -/
@[simp] lemma logOp_expOp (x : RexpCarrier (ExpToRexp M)) : logOp (expOp x) = x :=
  expOp_strictMono.injective (expOp_logOp (expOp_pos x))

/-- `logOp (x * y) = logOp x + logOp y` for `0 < x, 0 < y`. -/
lemma logOp_mul {x y : RexpCarrier (ExpToRexp M)} (hx : 0 < x) (hy : 0 < y) :
    logOp (x * y) = logOp x + logOp y :=
  expOp_strictMono.injective (by
    rw [expOp_logOp (mul_pos hx hy), expOp_add, expOp_logOp hx, expOp_logOp hy])

/-- **Exponential Polynomial Term Bridge**: realizing `Real.expPolyTerm P` in a model `M` of
`T_exp` coincides with `MvPolynomial.eval` in the ordered field `RexpCarrier (ExpToRexp M)`. -/
theorem realize_expPolyTerm_carrier {N : ℕ} (P : MvPolynomial (Fin N ⊕ Fin N) ℝ)
    (x : Fin N → M) :
    (⟨⟨(expPolyTerm P).realize x⟩⟩ : RexpCarrier (ExpToRexp M)) =
      MvPolynomial.eval
        (Sum.elim (fun i ↦ (⟨⟨x i⟩⟩ : RexpCarrier (ExpToRexp M)))
          (fun i ↦ expOp (⟨⟨x i⟩⟩ : RexpCarrier (ExpToRexp M))))
        (MvPolynomial.map (rexpRealHom (ExpToRexp M)) P) := by
  let RC := RexpCarrier (ExpToRexp M)
  let toRC : M → RC := fun a ↦ ⟨⟨a⟩⟩
  let envRC : Fin N ⊕ Fin N → RC :=
    Sum.elim (fun i ↦ toRC (x i)) (fun i ↦ expOp (toRC (x i)))
  have hmon : ∀ (d : Fin N ⊕ Fin N →₀ ℕ) (c : ℝ),
      toRC ((expPolyTerm (MvPolynomial.monomial d c)).realize x) =
        rexpRealHom (ExpToRexp M) c * ∏ s : Fin N ⊕ Fin N, (envRC s) ^ (d s) := by
    intro d c
    let v : Fin N ⊕ Fin N → Le.Term (Fin N ⊕ Fin 0) :=
      Sum.elim (fun i ↦ Term.var (Sum.inl i)) (fun i ↦ reExpAppTerm (Term.var (Sum.inl i)))
    let prodT : Le.Term (Fin N ⊕ Fin 0) :=
      (Finset.univ : Finset (Fin N ⊕ Fin N)).toList.foldr
        (fun s acc ↦ reMulTerm expFunctionFamily (rePowTerm expFunctionFamily (v s) (d s)) acc)
        (reConstTerm expFunctionFamily 1)
    let rhsT : Le.Term (Fin N ⊕ Fin 0) :=
      reMulTerm expFunctionFamily (reConstTerm expFunctionFamily c) prodT
    have hfold_real : ∀ (l : List (Fin N ⊕ Fin N)) (z : Fin N → ℝ),
        (l.foldr (fun s acc ↦
          reMulTerm expFunctionFamily (rePowTerm expFunctionFamily (v s) (d s)) acc)
          (reConstTerm expFunctionFamily 1)).realize (Sum.elim z Fin.elim0) =
        (l.map fun s ↦ (Sum.elim z (fun i ↦ Real.exp (z i)) s) ^ (d s)).prod := by
      intro l z
      induction l with
      | nil =>
        simp only [List.foldr_nil, realize_reConstTerm, real_funMap_const, List.map_nil,
          List.prod_nil]
      | cons a tl ih =>
        simp only [List.foldr_cons, realize_reMulTerm, real_funMap_mul, realize_rePowTerm_real,
          List.map_cons, List.prod_cons, ← ih]
        rcases a with i | i <;> simp [v]
    have hfold_M : ∀ (l : List (Fin N ⊕ Fin N)),
        toRC ((l.foldr (fun s acc ↦
          reMulTerm expFunctionFamily (rePowTerm expFunctionFamily (v s) (d s)) acc)
          (reConstTerm expFunctionFamily 1)).realize (Sum.elim x Fin.elim0)) =
        (l.map fun s ↦ (envRC s) ^ (d s)).prod := by
      intro l
      induction l with
      | nil =>
        simp only [List.foldr_nil, realize_reConstTerm, List.map_nil, List.prod_nil]
        exact RexpCarrier.ext (ExpToRexp.ext (by
          rw [← exp_const_val (M := M) 1, map_one]))
      | cons a tl ih =>
        have hpow_M : ∀ (u : Le.Term (Fin N ⊕ Fin 0)) (k : ℕ),
            toRC ((rePowTerm expFunctionFamily u k).realize (Sum.elim x Fin.elim0)) =
            (toRC (u.realize (Sum.elim x Fin.elim0))) ^ k := by
          intro u k
          induction k with
          | zero =>
            simp only [rePowTerm_zero, realize_reConstTerm, pow_zero]
            exact RexpCarrier.ext (ExpToRexp.ext (by
              rw [← exp_const_val (M := M) 1, map_one]))
          | succ k ihk =>
            rw [rePowTerm_succ, realize_reMulTerm, pow_succ, ← ihk]
            exact RexpCarrier.ext (ExpToRexp.ext
              (exp_mul_val
                (toRC ((rePowTerm expFunctionFamily u k).realize (Sum.elim x Fin.elim0)))
                (toRC (u.realize (Sum.elim x Fin.elim0)))).symm)
        let restT : Le.Term (Fin N ⊕ Fin 0) := tl.foldr (fun s acc ↦
          reMulTerm expFunctionFamily (rePowTerm expFunctionFamily (v s) (d s)) acc)
          (reConstTerm expFunctionFamily 1)
        simp only [List.foldr_cons, realize_reMulTerm, List.map_cons, List.prod_cons]
        have hmul : toRC (Structure.funMap (L := Le) (RealExpansionFunc.mulSym : Le.Functions 2)
            ![(rePowTerm expFunctionFamily (v a) (d a)).realize (Sum.elim x Fin.elim0),
              restT.realize (Sum.elim x Fin.elim0)]) =
            toRC ((rePowTerm expFunctionFamily (v a) (d a)).realize (Sum.elim x Fin.elim0)) *
            toRC (restT.realize (Sum.elim x Fin.elim0)) :=
          RexpCarrier.ext (ExpToRexp.ext
            (exp_mul_val
              (toRC ((rePowTerm expFunctionFamily (v a) (d a)).realize (Sum.elim x Fin.elim0)))
              (toRC (restT.realize (Sum.elim x Fin.elim0)))).symm)
        change toRC (Structure.funMap (L := Le) (RealExpansionFunc.mulSym : Le.Functions 2)
            ![(rePowTerm expFunctionFamily (v a) (d a)).realize (Sum.elim x Fin.elim0),
              restT.realize (Sum.elim x Fin.elim0)]) = _
        rw [hmul, ih, hpow_M]
        rcases a with i | i <;> simp [v, envRC, toRC, expOp]
    have hreal_eq : ∀ z : Fin N → ℝ,
        ((expPolyTerm (MvPolynomial.monomial d c)).relabel Sum.inl).realize
          (Sum.elim z Fin.elim0) = rhsT.realize (Sum.elim z Fin.elim0) := fun z ↦ by
      rw [Term.realize_relabel]
      change (expPolyTerm (MvPolynomial.monomial d c)).realize z = _
      rw [realize_expPolyTerm_real, evalExpPoly_def, MvPolynomial.eval_monomial]
      simp only [rhsT, realize_reMulTerm, real_funMap_mul, realize_reConstTerm, real_funMap_const,
        prodT, hfold_real]
      congr 1
      have hprod_toList : (List.map (fun s ↦ (Sum.elim z (fun i ↦ Real.exp (z i)) s) ^ d s)
          (Finset.univ : Finset (Fin N ⊕ Fin N)).toList).prod =
          ∏ s : Fin N ⊕ Fin N, (Sum.elim z (fun i ↦ Real.exp (z i)) s) ^ d s := by
        rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
      rw [hprod_toList, Finsupp.prod]
      refine Finset.prod_subset (Finset.subset_univ _) fun s _ hs ↦ ?_
      rw [Finsupp.notMem_support_iff.mp hs, pow_zero]
    have hM_eq := exp_transfer_eq (M := M)
      ((expPolyTerm (MvPolynomial.monomial d c)).relabel Sum.inl) rhsT hreal_eq x
    rw [Term.realize_relabel] at hM_eq
    have hleft :
        (expPolyTerm (MvPolynomial.monomial d c)).realize (Sum.elim x Fin.elim0 ∘ Sum.inl) =
          (expPolyTerm (MvPolynomial.monomial d c)).realize x := rfl
    rw [hleft] at hM_eq
    have hrhs_M : toRC (rhsT.realize (Sum.elim x Fin.elim0)) =
        rexpRealHom (ExpToRexp M) c * ∏ s : Fin N ⊕ Fin N, (envRC s) ^ (d s) := by
      have hmul : toRC (rhsT.realize (Sum.elim x Fin.elim0)) =
          rexpRealHom (ExpToRexp M) c * toRC (prodT.realize (Sum.elim x Fin.elim0)) := by
        apply RexpCarrier.ext; apply ExpToRexp.ext
        simp only [rhsT, realize_reMulTerm, realize_reConstTerm]
        rw [← exp_const_val (M := M) c]
        exact (exp_mul_val (rexpRealHom (ExpToRexp M) c)
          (toRC (prodT.realize (Sum.elim x Fin.elim0)))).symm
      rw [hmul, hfold_M]
      congr 1
      rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    calc toRC ((expPolyTerm (MvPolynomial.monomial d c)).realize x)
        = toRC (rhsT.realize (Sum.elim x Fin.elim0)) := by rw [hM_eq]
      _ = _ := hrhs_M
  let sumT : Le.Term (Fin N ⊕ Fin 0) :=
    (P.support.toList.map fun d ↦
      (expPolyTerm (MvPolynomial.monomial d (P.coeff d))).relabel Sum.inl).foldr
      (reAddTerm expFunctionFamily) (reConstTerm expFunctionFamily 0)
  have hsum_real : ∀ (l : List (Le.Term (Fin N ⊕ Fin 0))) (z : Fin N → ℝ),
      (l.foldr (reAddTerm expFunctionFamily) (reConstTerm expFunctionFamily 0)).realize
        (Sum.elim z Fin.elim0) = (l.map fun t ↦ t.realize (Sum.elim z Fin.elim0)).sum := by
    intro l z
    induction l with
    | nil =>
      simp only [List.foldr_nil, realize_reConstTerm, real_funMap_const, List.map_nil,
        List.sum_nil]
    | cons a tl ih =>
      simp only [List.foldr_cons, realize_reAddTerm, real_funMap_add, List.map_cons,
        List.sum_cons, ← ih]
  have hsum_M : ∀ (l : List (Le.Term (Fin N ⊕ Fin 0))),
      toRC ((l.foldr (reAddTerm expFunctionFamily) (reConstTerm expFunctionFamily 0)).realize
        (Sum.elim x Fin.elim0)) =
      (l.map fun t ↦ toRC (t.realize (Sum.elim x Fin.elim0))).sum := by
    intro l
    induction l with
    | nil =>
      simp only [List.foldr_nil, realize_reConstTerm, List.map_nil, List.sum_nil]
      exact RexpCarrier.ext (ExpToRexp.ext (by
        rw [← exp_const_val (M := M) 0, map_zero]))
    | cons a tl ih =>
      let restT : Le.Term (Fin N ⊕ Fin 0) :=
        tl.foldr (reAddTerm expFunctionFamily) (reConstTerm expFunctionFamily 0)
      simp only [List.foldr_cons, realize_reAddTerm, List.map_cons, List.sum_cons]
      have hadd : toRC (Structure.funMap (L := Le) (RealExpansionFunc.addSym : Le.Functions 2)
          ![a.realize (Sum.elim x Fin.elim0), restT.realize (Sum.elim x Fin.elim0)]) =
          toRC (a.realize (Sum.elim x Fin.elim0)) +
          toRC (restT.realize (Sum.elim x Fin.elim0)) :=
        RexpCarrier.ext (ExpToRexp.ext
          (exp_add_val (toRC (a.realize (Sum.elim x Fin.elim0)))
            (toRC (restT.realize (Sum.elim x Fin.elim0)))).symm)
      change toRC (Structure.funMap (L := Le) (RealExpansionFunc.addSym : Le.Functions 2)
          ![a.realize (Sum.elim x Fin.elim0), restT.realize (Sum.elim x Fin.elim0)]) = _
      rw [hadd, ih]
  have hreal_P : ∀ z : Fin N → ℝ,
      ((expPolyTerm P).relabel Sum.inl).realize (Sum.elim z Fin.elim0) =
        sumT.realize (Sum.elim z Fin.elim0) := fun z ↦ by
    rw [Term.realize_relabel]
    change (expPolyTerm P).realize z = _
    rw [realize_expPolyTerm_real, evalExpPoly_def, MvPolynomial.eval_eq']
    simp only [sumT, hsum_real, List.map_map]
    have hmap : List.map ((fun t ↦ Term.realize (Sum.elim z Fin.elim0) t) ∘ fun d ↦
          Term.relabel Sum.inl (expPolyTerm (MvPolynomial.monomial d (P.coeff d))))
          P.support.toList =
        List.map (fun d ↦ P.coeff d * ∏ s : Fin N ⊕ Fin N,
          (Sum.elim z (fun i ↦ Real.exp (z i)) s) ^ d s) P.support.toList := by
      refine List.map_congr_left fun d _ ↦ ?_
      rw [Function.comp_apply, Term.realize_relabel]
      change (expPolyTerm (MvPolynomial.monomial d (P.coeff d))).realize z = _
      rw [realize_expPolyTerm_real, evalExpPoly_def, MvPolynomial.eval_monomial, Finsupp.prod]
      congr 1
      refine Finset.prod_subset (Finset.subset_univ _) fun s _ hs ↦ ?_
      rw [Finsupp.notMem_support_iff.mp hs, pow_zero]
    rw [hmap]
    symm
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    rfl
  have hM_P := exp_transfer_eq (M := M) ((expPolyTerm P).relabel Sum.inl) sumT hreal_P x
  rw [Term.realize_relabel] at hM_P
  have hleft : (expPolyTerm P).realize (Sum.elim x Fin.elim0 ∘ Sum.inl) =
      (expPolyTerm P).realize x := rfl
  rw [hleft] at hM_P
  calc toRC ((expPolyTerm P).realize x)
      = toRC (sumT.realize (Sum.elim x Fin.elim0)) := by rw [hM_P]
    _ = ((P.support.toList.map fun d ↦
          toRC ((expPolyTerm (MvPolynomial.monomial d (P.coeff d))).realize x)).sum) := by
        simp only [sumT, hsum_M, List.map_map]
        congr 1
        refine List.map_congr_left fun d _ ↦ ?_
        rw [Function.comp_apply, Term.realize_relabel]; rfl
    _ = ∑ d ∈ P.support,
          rexpRealHom (ExpToRexp M) (P.coeff d) * ∏ s : Fin N ⊕ Fin N, (envRC s) ^ (d s) := by
        have hcong : List.map (fun d ↦
            toRC ((expPolyTerm (MvPolynomial.monomial d (P.coeff d))).realize x))
            P.support.toList =
          List.map (fun d ↦ rexpRealHom (ExpToRexp M) (P.coeff d) *
            ∏ s : Fin N ⊕ Fin N, (envRC s) ^ (d s)) P.support.toList :=
          List.map_congr_left fun d _ ↦ hmon d (P.coeff d)
        rw [hcong, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    _ = MvPolynomial.eval envRC (MvPolynomial.map (rexpRealHom (ExpToRexp M)) P) := by
        rw [MvPolynomial.eval_map, MvPolynomial.eval₂_eq']

end

end ExpOpProperties

end Real
