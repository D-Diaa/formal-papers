module

public import PaperLib.ModelTheory.Semantics.Locality
public import Mathlib.ModelTheory.Graph

/-!
# Finite-Variable First-Order Syntax ($FO^k$) and Equivalence

This module defines finite-variable finitary first-order formulas (`FO^k`) with fixed variable
slots `Fin k`, their free-variable supports, Tarskian realization, slot-weakening `castLE`,
standard translations into Mathlib's `L.Formula (Fin k)` and `L.Sentence` (valid on all structures
including empty carriers), isomorphism invariance, `FO^k`-equivalence and distinguishability, and
nontrivial `Fin 2` separation witnesses over `Language.graph`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `PaperLib.FirstOrder.Language.FinVarFormula`,
  `PaperLib.FirstOrder.Language.FinVarFormula.freeVars`,
  `PaperLib.FirstOrder.Language.FinVarFormula.Realize`,
  `PaperLib.FirstOrder.Language.FinVarFormula.castLE`,
  `PaperLib.FirstOrder.Language.FinVarFormula.toFormula`: syntax, free-variable support,
  semantics, weakening, and standard formula translation for `FO^k`.
- `PaperLib.FirstOrder.Language.FinVarSentence`,
  `PaperLib.FirstOrder.Language.FinVarSentence.toSentence`,
  `PaperLib.FirstOrder.Language.FinVarSentence.Realize`,
  `PaperLib.FirstOrder.Language.FinVarSentence.realize_iff_formula`,
  `PaperLib.FirstOrder.Language.FinVarSentence.castLE`: finite-variable sentences, sentence
  translation, satisfaction on arbitrary carriers, and weakening.
- `PaperLib.FirstOrder.Language.FinVarEquiv`,
  `PaperLib.FirstOrder.Language.FinVarDistinguishable`,
  `PaperLib.FirstOrder.Language.not_finVarDistinguishable_iff_finVarEquiv`,
  `PaperLib.FirstOrder.Language.Equiv.finVarEquiv`: `FO^k`-equivalence and distinguishability.
- `PaperLib.FirstOrder.Language.finVarEquiv_one_bot_top_fin_two`,
  `PaperLib.FirstOrder.Language.finVarDistinguishable_two_bot_top_fin_two`,
  `PaperLib.FirstOrder.Language.exists_finVarDistinguishable_separation_fin_two`: nontrivial `Fin 2`
  witnesses separating `FinVarDistinguishable` and `¬ FinVarDistinguishable`.

## References

- N. Immerman and D. Kozen (1989), *Definability with bounded number of bound variables*,
  Information and Computation **83**(2), 121–139, `doi:10.1016/0890-5401(89)90055-2`.
- M. Otto (1997), *Bounded Variable Logics and Counting*, Springer,
  `doi:10.1007/978-3-662-21676-7`.
- L. Libkin (2004), *Elements of Finite Model Theory*, Springer,
  `doi:10.1007/978-3-662-07003-1`.
- I. Hodkinson (1993), *Finite variable logics*, Bull. Eur. Assoc. Theor. Comput. Sci. **51**,
  111–140.
-/

public section

universe u v w w' w'' uβ

namespace PaperLib.FirstOrder.Language

open _root_.FirstOrder _root_.FirstOrder.Language

/-! ### Finitary finite-variable formulas ($FO^k$) -/

/-- A finitary first-order formula using at most the `k` variable slots `Fin k`, where every
quantifier binds and possibly re-binds one of those `k` variable names. -/
inductive FinVarFormula (L : Language.{u, v}) (k : ℕ) : Type (max u v) where
  /-- Logical falsehood `⊥`. -/
  | falsum : FinVarFormula L k
  /-- Equality between two terms over `Fin k`. -/
  | equal (t₁ t₂ : L.Term (Fin k)) : FinVarFormula L k
  /-- An `l`-ary relation symbol applied to terms over `Fin k`. -/
  | rel {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (Fin k)) : FinVarFormula L k
  /-- Material implication `φ → ψ`. -/
  | imp (φ ψ : FinVarFormula L k) : FinVarFormula L k
  /-- Universal quantification over the variable slot `i : Fin k`. -/
  | all (i : Fin k) (φ : FinVarFormula L k) : FinVarFormula L k

namespace FinVarFormula

section Connectives

variable {L : Language.{u, v}} {k : ℕ}

/-- Logical negation `φ.imp .falsum` in `FinVarFormula`. -/
@[expose, match_pattern]
protected def not (φ : FinVarFormula L k) : FinVarFormula L k := φ.imp .falsum

/-- Logical truth `FinVarFormula.not .falsum`. -/
@[expose]
protected def verum : FinVarFormula L k := FinVarFormula.not .falsum

instance : Bot (FinVarFormula L k) := ⟨.falsum⟩

instance : Top (FinVarFormula L k) := ⟨FinVarFormula.verum⟩

instance : Inhabited (FinVarFormula L k) := ⟨⊥⟩

instance : Min (FinVarFormula L k) := ⟨fun φ ψ ↦ (φ.imp ψ.not).not⟩

instance : Max (FinVarFormula L k) := ⟨fun φ ψ ↦ φ.not.imp ψ⟩

/-- Logical biconditional `(φ.imp ψ) ⊓ (ψ.imp φ)` in `FinVarFormula`. -/
@[expose]
protected def iff (φ ψ : FinVarFormula L k) : FinVarFormula L k := φ.imp ψ ⊓ ψ.imp φ

/-- Existential quantification over variable slot `i : Fin k` in `FinVarFormula`. -/
@[expose, match_pattern]
protected def ex (i : Fin k) (φ : FinVarFormula L k) : FinVarFormula L k := (all i φ.not).not

/-- Finite conjunction over a list of `FinVarFormula`s. -/
@[expose]
def listInf (l : List (FinVarFormula L k)) : FinVarFormula L k := l.foldr (· ⊓ ·) ⊤

/-- Finite disjunction over a list of `FinVarFormula`s. -/
@[expose]
def listSup (l : List (FinVarFormula L k)) : FinVarFormula L k := l.foldr (· ⊔ ·) ⊥

/-- Finite conjunction over a finite index type `β`. -/
@[expose]
noncomputable def iInf {β : Type uβ} [Finite β] (f : β → FinVarFormula L k) : FinVarFormula L k :=
  let _ := Fintype.ofFinite β
  listInf ((Finset.univ : Finset β).toList.map f)

/-- Finite disjunction over a finite index type `β`. -/
@[expose]
noncomputable def iSup {β : Type uβ} [Finite β] (f : β → FinVarFormula L k) : FinVarFormula L k :=
  let _ := Fintype.ofFinite β
  listSup ((Finset.univ : Finset β).toList.map f)

/-- Definitional unfolding of `⊥` in `FinVarFormula`. -/
theorem bot_def : (⊥ : FinVarFormula L k) = falsum := rfl

/-- Definitional unfolding of `⊤` in `FinVarFormula`. -/
theorem top_def : (⊤ : FinVarFormula L k) = FinVarFormula.not falsum := rfl

/-- Definitional unfolding of `FinVarFormula.not`. -/
theorem not_def (φ : FinVarFormula L k) : φ.not = φ.imp falsum := rfl

/-- Definitional unfolding of `φ ⊓ ψ` in `FinVarFormula`. -/
theorem inf_def (φ ψ : FinVarFormula L k) : φ ⊓ ψ = (φ.imp ψ.not).not := rfl

/-- Definitional unfolding of `φ ⊔ ψ` in `FinVarFormula`. -/
theorem sup_def (φ ψ : FinVarFormula L k) : φ ⊔ ψ = φ.not.imp ψ := rfl

/-- Definitional unfolding of `FinVarFormula.iff`. -/
theorem iff_def (φ ψ : FinVarFormula L k) : φ.iff ψ = φ.imp ψ ⊓ ψ.imp φ := rfl

/-- Definitional unfolding of `FinVarFormula.ex`. -/
theorem ex_def (i : Fin k) (φ : FinVarFormula L k) : φ.ex i = (all i φ.not).not := rfl

/-- Definitional unfolding of `FinVarFormula.listInf`. -/
theorem listInf_def (l : List (FinVarFormula L k)) : listInf l = l.foldr (· ⊓ ·) ⊤ := rfl

/-- Definitional unfolding of `FinVarFormula.listSup`. -/
theorem listSup_def (l : List (FinVarFormula L k)) : listSup l = l.foldr (· ⊔ ·) ⊥ := rfl

end Connectives

section FreeVarsAndRealize

variable {L : Language.{u, v}} {k : ℕ}

/-- The finite set of free variable slots `Fin k` occurring unbound in a `FinVarFormula`. -/
@[expose] def freeVars : FinVarFormula L k → Finset (Fin k)
  | falsum => ∅
  | equal t₁ t₂ => t₁.varFinset ∪ t₂.varFinset
  | rel _ ts => Finset.univ.biUnion fun r ↦ (ts r).varFinset
  | imp φ ψ => φ.freeVars ∪ ψ.freeVars
  | all i φ => φ.freeVars.erase i

/-- Recursive characterization of `FinVarFormula.freeVars`. -/
theorem freeVars_def (φ : FinVarFormula L k) :
    φ.freeVars = match φ with
      | falsum => ∅ | equal t₁ t₂ => t₁.varFinset ∪ t₂.varFinset
      | rel _ ts => Finset.univ.biUnion fun r ↦ (ts r).varFinset
      | imp φ₁ φ₂ => φ₁.freeVars ∪ φ₂.freeVars | all i θ => θ.freeVars.erase i := by
  cases φ <;> rfl

@[simp, grind =] theorem freeVars_falsum : (falsum : FinVarFormula L k).freeVars = ∅ := rfl

@[simp, grind =] theorem freeVars_bot : (⊥ : FinVarFormula L k).freeVars = ∅ := rfl

@[simp, grind =] theorem freeVars_equal (t₁ t₂ : L.Term (Fin k)) :
    (equal t₁ t₂ : FinVarFormula L k).freeVars = t₁.varFinset ∪ t₂.varFinset := rfl

@[simp, grind =] theorem freeVars_rel {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (Fin k)) :
    (rel R ts : FinVarFormula L k).freeVars = Finset.univ.biUnion fun r ↦ (ts r).varFinset := rfl

@[simp, grind =] theorem freeVars_imp (φ ψ : FinVarFormula L k) :
    (φ.imp ψ).freeVars = φ.freeVars ∪ ψ.freeVars := rfl

@[simp, grind =] theorem freeVars_all (i : Fin k) (φ : FinVarFormula L k) :
    (all i φ).freeVars = φ.freeVars.erase i := rfl

@[simp, grind =] theorem freeVars_not (φ : FinVarFormula L k) : φ.not.freeVars = φ.freeVars := by
  simp [not_def]

@[simp, grind =] theorem freeVars_top : (⊤ : FinVarFormula L k).freeVars = ∅ := by
  simp [top_def]

@[simp, grind =] theorem freeVars_inf (φ ψ : FinVarFormula L k) :
    (φ ⊓ ψ).freeVars = φ.freeVars ∪ ψ.freeVars := by
  simp [inf_def]

@[simp, grind =] theorem freeVars_sup (φ ψ : FinVarFormula L k) :
    (φ ⊔ ψ).freeVars = φ.freeVars ∪ ψ.freeVars := by
  simp [sup_def]

@[simp, grind =] theorem freeVars_iff (φ ψ : FinVarFormula L k) :
    (φ.iff ψ).freeVars = φ.freeVars ∪ ψ.freeVars := by
  simp [iff_def, Finset.union_comm ψ.freeVars]

@[simp, grind =] theorem freeVars_ex (i : Fin k) (φ : FinVarFormula L k) :
    (φ.ex i).freeVars = φ.freeVars.erase i := by
  simp [ex_def]

@[simp, grind =] theorem mem_freeVars_listInf (l : List (FinVarFormula L k)) (i : Fin k) :
    i ∈ (listInf l).freeVars ↔ ∃ φ ∈ l, i ∈ φ.freeVars := by
  induction l with
  | nil => simp [listInf_def]
  | cons φ l ih =>
    rw [listInf_def, List.foldr_cons]
    simp only [← listInf_def, freeVars_inf, Finset.mem_union, ih, List.mem_cons, exists_eq_or_imp]

@[simp, grind =] theorem mem_freeVars_listSup (l : List (FinVarFormula L k)) (i : Fin k) :
    i ∈ (listSup l).freeVars ↔ ∃ φ ∈ l, i ∈ φ.freeVars := by
  induction l with
  | nil => simp [listSup_def]
  | cons φ l ih =>
    rw [listSup_def, List.foldr_cons]
    simp only [← listSup_def, freeVars_sup, Finset.mem_union, ih, List.mem_cons, exists_eq_or_imp]

@[simp, grind =] theorem freeVars_iInf {β : Type uβ} [Fintype β] (f : β → FinVarFormula L k) :
    (iInf f).freeVars = Finset.univ.biUnion fun b ↦ (f b).freeVars := by
  ext i
  rw [iInf, mem_freeVars_listInf, Finset.mem_biUnion]
  constructor
  · rintro ⟨_, hmem, hi⟩
    rw [List.mem_map] at hmem
    rcases hmem with ⟨b, _, rfl⟩
    exact ⟨b, Finset.mem_univ b, hi⟩
  · rintro ⟨b, _, hi⟩
    have hmem : b ∈ (@Finset.univ β (Fintype.ofFinite β)).toList :=
      Finset.mem_toList.mpr (@Finset.mem_univ β (Fintype.ofFinite β) b)
    exact ⟨f b, List.mem_map.mpr ⟨b, hmem, rfl⟩, hi⟩

@[simp, grind =] theorem freeVars_iSup {β : Type uβ} [Fintype β] (f : β → FinVarFormula L k) :
    (iSup f).freeVars = Finset.univ.biUnion fun b ↦ (f b).freeVars := by
  ext i
  rw [iSup, mem_freeVars_listSup, Finset.mem_biUnion]
  constructor
  · rintro ⟨_, hmem, hi⟩
    rw [List.mem_map] at hmem
    rcases hmem with ⟨b, _, rfl⟩
    exact ⟨b, Finset.mem_univ b, hi⟩
  · rintro ⟨b, _, hi⟩
    have hmem : b ∈ (@Finset.univ β (Fintype.ofFinite β)).toList :=
      Finset.mem_toList.mpr (@Finset.mem_univ β (Fintype.ofFinite β) b)
    exact ⟨f b, List.mem_map.mpr ⟨b, hmem, rfl⟩, hi⟩

/-- Membership of a free variable in a finite conjunction over an arbitrary `[Finite β]`. -/
theorem mem_freeVars_iInf {β : Type uβ} [Finite β] (f : β → FinVarFormula L k) (i : Fin k) :
    i ∈ (iInf f).freeVars ↔ ∃ b : β, i ∈ (f b).freeVars := by
  let _ := Fintype.ofFinite β
  simp [freeVars_iInf]

/-- Membership of a free variable in a finite disjunction over an arbitrary `[Finite β]`. -/
theorem mem_freeVars_iSup {β : Type uβ} [Finite β] (f : β → FinVarFormula L k) (i : Fin k) :
    i ∈ (iSup f).freeVars ↔ ∃ b : β, i ∈ (f b).freeVars := by
  let _ := Fintype.ofFinite β
  simp [freeVars_iSup]

/-- A finite conjunction `iInf f` has empty free variables iff every branch does. -/
theorem freeVars_iInf_eq_empty {β : Type uβ} [Finite β] (f : β → FinVarFormula L k) :
    (iInf f).freeVars = ∅ ↔ ∀ b : β, (f b).freeVars = ∅ := by
  simp only [Finset.eq_empty_iff_forall_notMem, mem_freeVars_iInf, not_exists]
  exact ⟨fun h b i ↦ h i b, fun h i b ↦ h b i⟩

/-- A finite disjunction `iSup f` has empty free variables iff every branch does. -/
theorem freeVars_iSup_eq_empty {β : Type uβ} [Finite β] (f : β → FinVarFormula L k) :
    (iSup f).freeVars = ∅ ↔ ∀ b : β, (f b).freeVars = ∅ := by
  simp only [Finset.eq_empty_iff_forall_notMem, mem_freeVars_iSup, not_exists]
  exact ⟨fun h b i ↦ h i b, fun h i b ↦ h b i⟩

/-- Tarskian realization of a `FinVarFormula L k` in an `L`-structure `M` under `v : Fin k → M`. -/
@[expose] def Realize {M : Type w} [L.Structure M] : FinVarFormula L k → (Fin k → M) → Prop
  | falsum, _ => False
  | equal t₁ t₂, v => t₁.realize v = t₂.realize v
  | rel R ts, v => Structure.RelMap R fun r ↦ (ts r).realize v
  | imp φ ψ, v => φ.Realize v → ψ.Realize v
  | all i φ, v => ∀ x : M, φ.Realize (Function.update v i x)

/-- Recursive characterization of `FinVarFormula.Realize`. -/
theorem realize_def {M : Type w} [L.Structure M] (φ : FinVarFormula L k) (v : Fin k → M) :
    φ.Realize v = match φ with
      | falsum => False | equal t₁ t₂ => t₁.realize v = t₂.realize v
      | rel R ts => Structure.RelMap R fun r ↦ (ts r).realize v
      | imp φ₁ φ₂ => φ₁.Realize v → φ₂.Realize v
      | all i θ => ∀ x : M, θ.Realize (Function.update v i x) := by
  cases φ <;> rfl

section RealizeLemmas

variable {M : Type w} [L.Structure M] {v : Fin k → M}

@[simp, grind =] theorem realize_falsum : (falsum : FinVarFormula L k).Realize v ↔ False := Iff.rfl

@[simp, grind =] theorem realize_bot : (⊥ : FinVarFormula L k).Realize v ↔ False := Iff.rfl

@[simp, grind =] theorem realize_equal (t₁ t₂ : L.Term (Fin k)) :
    (equal t₁ t₂ : FinVarFormula L k).Realize v ↔ t₁.realize v = t₂.realize v := Iff.rfl

@[simp, grind =] theorem realize_rel {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (Fin k)) :
    (rel R ts : FinVarFormula L k).Realize v ↔ Structure.RelMap R fun r ↦ (ts r).realize v :=
  Iff.rfl

@[simp, grind =] theorem realize_imp (φ ψ : FinVarFormula L k) :
    (φ.imp ψ).Realize v ↔ (φ.Realize v → ψ.Realize v) := Iff.rfl

@[simp, grind =] theorem realize_all (i : Fin k) (φ : FinVarFormula L k) :
    (all i φ).Realize v ↔ ∀ x : M, φ.Realize (Function.update v i x) := Iff.rfl

@[simp, grind =] theorem realize_not (φ : FinVarFormula L k) :
    φ.not.Realize v ↔ ¬ φ.Realize v := Iff.rfl

@[simp, grind =] theorem realize_top : (⊤ : FinVarFormula L k).Realize v ↔ True := by
  simp [top_def]

@[simp, grind =] theorem realize_inf (φ ψ : FinVarFormula L k) :
    (φ ⊓ ψ).Realize v ↔ φ.Realize v ∧ ψ.Realize v := by
  simp [inf_def]

@[simp, grind =] theorem realize_sup (φ ψ : FinVarFormula L k) :
    (φ ⊔ ψ).Realize v ↔ φ.Realize v ∨ ψ.Realize v := by
  simp only [sup_def, realize_imp, realize_not]; tauto

@[simp, grind =] theorem realize_iff (φ ψ : FinVarFormula L k) :
    (φ.iff ψ).Realize v ↔ (φ.Realize v ↔ ψ.Realize v) := by
  simp [iff_def, _root_.iff_def]

@[simp, grind =] theorem realize_ex (i : Fin k) (φ : FinVarFormula L k) :
    (φ.ex i).Realize v ↔ ∃ x : M, φ.Realize (Function.update v i x) := by
  simp [ex_def]

@[simp, grind =] theorem realize_listInf (l : List (FinVarFormula L k)) :
    (listInf l).Realize v ↔ ∀ φ ∈ l, φ.Realize v := by
  induction l with
  | nil => simp [listInf_def]
  | cons φ l ih =>
    rw [listInf_def, List.foldr_cons]
    simp only [← listInf_def, realize_inf, ih, List.mem_cons, forall_eq_or_imp]

@[simp, grind =] theorem realize_listSup (l : List (FinVarFormula L k)) :
    (listSup l).Realize v ↔ ∃ φ ∈ l, φ.Realize v := by
  induction l with
  | nil => simp [listSup_def]
  | cons φ l ih =>
    rw [listSup_def, List.foldr_cons]
    simp only [← listSup_def, realize_sup, ih, List.mem_cons, exists_eq_or_imp]

@[simp, grind =] theorem realize_iInf {β : Type uβ} [Finite β] (f : β → FinVarFormula L k) :
    (iInf f).Realize v ↔ ∀ b : β, (f b).Realize v := by
  let _ := Fintype.ofFinite β
  simp [iInf]

@[simp, grind =] theorem realize_iSup {β : Type uβ} [Finite β] (f : β → FinVarFormula L k) :
    (iSup f).Realize v ↔ ∃ b : β, (f b).Realize v := by
  let _ := Fintype.ofFinite β
  simp [iSup]

/-- Valuation locality for `FinVarFormula`: two valuations agreeing on `φ.freeVars` realize `φ`
identically. -/
theorem realize_congr_freeVars {φ : FinVarFormula L k} {v v' : Fin k → M}
    (h : ∀ i ∈ φ.freeVars, v i = v' i) : φ.Realize v ↔ φ.Realize v' := by
  induction φ generalizing v v' with
  | falsum => rfl
  | equal t₁ t₂ =>
    simp only [freeVars_equal, Finset.mem_union] at h
    have h₁ : t₁.realize v = t₁.realize v' :=
      Term.realize_congr_varSet fun i hi ↦
        h i (Or.inl (Finset.mem_coe.mp (t₁.coe_varFinset.symm ▸ hi)))
    have h₂ : t₂.realize v = t₂.realize v' :=
      Term.realize_congr_varSet fun i hi ↦
        h i (Or.inr (Finset.mem_coe.mp (t₂.coe_varFinset.symm ▸ hi)))
    simp [h₁, h₂]
  | rel R ts =>
    simp only [freeVars_rel, Finset.mem_biUnion, Finset.mem_univ, true_and] at h
    have hts : (fun r ↦ (ts r).realize v) = fun r ↦ (ts r).realize v' :=
      funext fun r ↦ Term.realize_congr_varSet fun i hi ↦
        h i ⟨r, Finset.mem_coe.mp ((ts r).coe_varFinset.symm ▸ hi)⟩
    simp [hts]
  | imp φ ψ ihφ ihψ =>
    simp only [freeVars_imp, Finset.mem_union] at h
    exact imp_congr (ihφ fun i hi ↦ h i (Or.inl hi)) (ihψ fun i hi ↦ h i (Or.inr hi))
  | all i φ ih =>
    simp only [freeVars_all, Finset.mem_erase] at h
    refine forall_congr' fun x ↦ ih fun j hj ↦ ?_
    by_cases hji : j = i
    · simp [hji]
    · simp [hji, h j ⟨hji, hj⟩]

end RealizeLemmas

end FreeVarsAndRealize

section CastLE

variable {L : Language.{u, v}} {m n : ℕ}

/-- Embed a `FinVarFormula L m` into `FinVarFormula L n` along `h : m ≤ n` by casting every
variable slot via `Fin.castLE h`. -/
@[expose] def castLE (h : m ≤ n) : FinVarFormula L m → FinVarFormula L n
  | falsum => falsum
  | equal t₁ t₂ => equal (t₁.relabel (Fin.castLE h)) (t₂.relabel (Fin.castLE h))
  | rel R ts => rel R fun r ↦ (ts r).relabel (Fin.castLE h)
  | imp φ ψ => (φ.castLE h).imp (ψ.castLE h)
  | all i φ => all (Fin.castLE h i) (φ.castLE h)

/-- Recursive characterization of `FinVarFormula.castLE`. -/
theorem castLE_def (h : m ≤ n) (φ : FinVarFormula L m) :
    φ.castLE h = match φ with
      | falsum => falsum
      | equal t₁ t₂ => equal (t₁.relabel (Fin.castLE h)) (t₂.relabel (Fin.castLE h))
      | rel R ts => rel R fun r ↦ (ts r).relabel (Fin.castLE h)
      | imp φ₁ φ₂ => (φ₁.castLE h).imp (φ₂.castLE h)
      | all i θ => all (Fin.castLE h i) (θ.castLE h) := by
  cases φ <;> rfl

@[simp, grind =] theorem castLE_falsum (h : m ≤ n) :
    (falsum : FinVarFormula L m).castLE h = falsum := rfl

@[simp, grind =] theorem castLE_bot (h : m ≤ n) :
    (⊥ : FinVarFormula L m).castLE h = ⊥ := rfl

@[simp, grind =] theorem castLE_equal (h : m ≤ n) (t₁ t₂ : L.Term (Fin m)) :
    (equal t₁ t₂ : FinVarFormula L m).castLE h =
      equal (t₁.relabel (Fin.castLE h)) (t₂.relabel (Fin.castLE h)) := rfl

@[simp, grind =] theorem castLE_rel (h : m ≤ n) {l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.Term (Fin m)) :
    (rel R ts : FinVarFormula L m).castLE h = rel R fun r ↦ (ts r).relabel (Fin.castLE h) := rfl

@[simp, grind =] theorem castLE_imp (h : m ≤ n) (φ ψ : FinVarFormula L m) :
    (φ.imp ψ).castLE h = (φ.castLE h).imp (ψ.castLE h) := rfl

@[simp, grind =] theorem castLE_all (h : m ≤ n) (i : Fin m) (φ : FinVarFormula L m) :
    (all i φ).castLE h = all (Fin.castLE h i) (φ.castLE h) := rfl

@[simp, grind =] theorem castLE_not (h : m ≤ n) (φ : FinVarFormula L m) :
    φ.not.castLE h = (φ.castLE h).not := rfl

@[simp, grind =] theorem castLE_top (h : m ≤ n) :
    (⊤ : FinVarFormula L m).castLE h = ⊤ := rfl

@[simp, grind =] theorem castLE_inf (h : m ≤ n) (φ ψ : FinVarFormula L m) :
    (φ ⊓ ψ).castLE h = φ.castLE h ⊓ ψ.castLE h := rfl

@[simp, grind =] theorem castLE_sup (h : m ≤ n) (φ ψ : FinVarFormula L m) :
    (φ ⊔ ψ).castLE h = φ.castLE h ⊔ ψ.castLE h := rfl

@[simp, grind =] theorem castLE_iff (h : m ≤ n) (φ ψ : FinVarFormula L m) :
    (φ.iff ψ).castLE h = (φ.castLE h).iff (ψ.castLE h) := rfl

@[simp, grind =] theorem castLE_ex (h : m ≤ n) (i : Fin m) (φ : FinVarFormula L m) :
    (φ.ex i).castLE h = (φ.castLE h).ex (Fin.castLE h i) := rfl

/-- Casting along `n ≤ n` is the identity. -/
@[simp] theorem castLE_rfl (h : n ≤ n) (φ : FinVarFormula L n) : φ.castLE h = φ := by
  induction φ with
  | falsum => rfl
  | equal _ _ => simp
  | rel _ _ => simp
  | imp _ _ ihφ ihψ => simp [ihφ, ihψ]
  | all _ _ ih => simp [ih]

/-- Casting along `m ≤ n` then `n ≤ p` agrees with casting directly along `m ≤ p`. -/
@[simp] theorem castLE_castLE {p : ℕ} (h₁ : m ≤ n) (h₂ : n ≤ p) (φ : FinVarFormula L m) :
    (φ.castLE h₁).castLE h₂ = φ.castLE (h₁.trans h₂) := by
  induction φ with
  | falsum => rfl
  | equal _ _ => simp [Function.comp_def]
  | rel _ _ => simp [Function.comp_def]
  | imp _ _ ihφ ihψ => simp [ihφ, ihψ]
  | all _ _ ih => simp [ih]

private lemma varFinset_relabel_castLE (h : m ≤ n) (t : L.Term (Fin m)) :
    (t.relabel (Fin.castLE h)).varFinset =
      t.varFinset.map ⟨Fin.castLE h, Fin.castLE_injective h⟩ := by
  induction t with
  | var _ => simp
  | func _ _ ih =>
    ext j
    simp only [Term.relabel, Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and, ih,
      Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨r, a, ha, rfl⟩; exact ⟨a, ⟨r, ha⟩, rfl⟩
    · rintro ⟨a, ⟨r, ha⟩, rfl⟩; exact ⟨r, a, ha, rfl⟩

/-- `castLE` maps free variables by the embedding `Fin.castLE h`. -/
@[simp, grind =] theorem freeVars_castLE (h : m ≤ n) (φ : FinVarFormula L m) :
    (φ.castLE h).freeVars = φ.freeVars.map ⟨Fin.castLE h, Fin.castLE_injective h⟩ := by
  induction φ with
  | falsum => simp
  | equal _ _ => simp [varFinset_relabel_castLE, Finset.map_union]
  | rel _ ts =>
    ext j
    simp only [castLE_rel, freeVars_rel, Finset.mem_biUnion, Finset.mem_univ, true_and,
      varFinset_relabel_castLE, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨r, a, ha, rfl⟩; exact ⟨a, ⟨r, ha⟩, rfl⟩
    · rintro ⟨a, ⟨r, ha⟩, rfl⟩; exact ⟨r, a, ha, rfl⟩
  | imp _ _ ihφ ihψ => simp [ihφ, ihψ, Finset.map_union]
  | all i _ ih =>
    ext j
    simp only [castLE_all, freeVars_all, Finset.mem_erase, ih, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hne, a, ha, rfl⟩
      exact ⟨a, ⟨fun hai ↦ hne (congrArg _ hai), ha⟩, rfl⟩
    · rintro ⟨a, ⟨hne, ha⟩, rfl⟩
      exact ⟨fun heq ↦ hne (Fin.castLE_injective h heq), a, ha, rfl⟩

/-- `castLE` preserves emptiness of free variables. -/
theorem freeVars_castLE_eq_empty (h : m ≤ n) {φ : FinVarFormula L m} (hφ : φ.freeVars = ∅) :
    (φ.castLE h).freeVars = ∅ := by
  simp [hφ]

/-- Realization of `φ.castLE h` under `v : Fin n → M` agrees with `φ` under `v ∘ Fin.castLE h`. -/
@[simp, grind =] theorem realize_castLE {M : Type w} [L.Structure M] (h : m ≤ n)
    (φ : FinVarFormula L m) (v : Fin n → M) :
    (φ.castLE h).Realize v ↔ φ.Realize (v ∘ Fin.castLE h) := by
  induction φ generalizing v with
  | falsum => rfl
  | equal _ _ => simp
  | rel _ _ => simp [Function.comp_def]
  | imp _ _ ihφ ihψ => simp [ihφ, ihψ]
  | all i φ ih =>
    simp only [castLE_all, realize_all]
    refine forall_congr' fun x ↦ ?_
    rw [ih, Function.update_comp_eq_of_injective _ (Fin.castLE_injective h)]

end CastLE

section StandardTranslation

variable {L : Language.{u, v}} {k : ℕ}

/-- Standard translation of a finite-variable formula `FinVarFormula L k` into Mathlib's
`L.Formula (Fin k)` (`L.BoundedFormula (Fin k) 0`). -/
@[expose] def toFormula : FinVarFormula L k → L.Formula (Fin k)
  | falsum => .falsum
  | equal t₁ t₂ => t₁.equal t₂
  | rel R ts => R.formula ts
  | imp φ ψ => φ.toFormula.imp ψ.toFormula
  | all i φ =>
      (BoundedFormula.relabel (fun j : Fin k ↦ if j = i then Sum.inr (0 : Fin 1) else Sum.inl j)
        φ.toFormula).all

/-- Recursive characterization of `FinVarFormula.toFormula`. -/
theorem toFormula_def (φ : FinVarFormula L k) :
    φ.toFormula = match φ with
      | falsum => .falsum | equal t₁ t₂ => t₁.equal t₂ | rel R ts => R.formula ts
      | imp φ₁ φ₂ => φ₁.toFormula.imp φ₂.toFormula
      | all i θ =>
          (BoundedFormula.relabel (fun j : Fin k ↦ if j = i then Sum.inr (0 : Fin 1) else Sum.inl j)
            θ.toFormula).all := by
  cases φ <;> rfl

@[simp, grind =] theorem toFormula_falsum :
    (falsum : FinVarFormula L k).toFormula = .falsum := rfl

@[simp, grind =] theorem toFormula_bot :
    (⊥ : FinVarFormula L k).toFormula = ⊥ := rfl

@[simp, grind =] theorem toFormula_equal (t₁ t₂ : L.Term (Fin k)) :
    (equal t₁ t₂ : FinVarFormula L k).toFormula = t₁.equal t₂ := rfl

@[simp, grind =] theorem toFormula_rel {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (Fin k)) :
    (rel R ts : FinVarFormula L k).toFormula = R.formula ts := rfl

@[simp, grind =] theorem toFormula_imp (φ ψ : FinVarFormula L k) :
    (φ.imp ψ).toFormula = φ.toFormula.imp ψ.toFormula := rfl

@[simp, grind =] theorem toFormula_all (i : Fin k) (φ : FinVarFormula L k) :
    (all i φ).toFormula =
      (BoundedFormula.relabel (fun j : Fin k ↦ if j = i then Sum.inr (0 : Fin 1) else Sum.inl j)
        φ.toFormula).all := rfl

@[simp, grind =] theorem toFormula_not (φ : FinVarFormula L k) :
    φ.not.toFormula = φ.toFormula.not := rfl

@[simp, grind =] theorem toFormula_top :
    (⊤ : FinVarFormula L k).toFormula = ⊤ := rfl

@[simp, grind =] theorem toFormula_inf (φ ψ : FinVarFormula L k) :
    (φ ⊓ ψ).toFormula = φ.toFormula ⊓ ψ.toFormula := rfl

@[simp, grind =] theorem toFormula_sup (φ ψ : FinVarFormula L k) :
    (φ ⊔ ψ).toFormula = φ.toFormula ⊔ ψ.toFormula := rfl

@[simp, grind =] theorem toFormula_iff (φ ψ : FinVarFormula L k) :
    (φ.iff ψ).toFormula = φ.toFormula.iff ψ.toFormula := rfl

@[simp, grind =] theorem toFormula_ex (i : Fin k) (φ : FinVarFormula L k) :
    (φ.ex i).toFormula =
      (BoundedFormula.relabel (fun j : Fin k ↦ if j = i then Sum.inr (0 : Fin 1) else Sum.inl j)
        φ.toFormula).ex := rfl

/-- The standard translation `toFormula` preserves realization under every valuation `v`. -/
@[simp, grind =] theorem toFormula_realize {M : Type w} [L.Structure M] (φ : FinVarFormula L k)
    (v : Fin k → M) : φ.toFormula.Realize v ↔ φ.Realize v := by
  induction φ generalizing v with
  | falsum => rfl
  | equal _ _ => simp
  | rel _ _ => simp
  | imp _ _ ihφ ihψ => simp [ihφ, ihψ]
  | all i φ ih =>
    simp only [toFormula_all, Formula.Realize, BoundedFormula.realize_all,
      BoundedFormula.realize_relabel, realize_all]
    refine forall_congr' fun x ↦ ?_
    have hsub : (Fin.snoc (default : Fin 0 → M) x ∘ Fin.natAdd 1 : Fin 0 → M) = default :=
      Subsingleton.elim _ _
    have hv : (Sum.elim v (Fin.snoc (default : Fin 0 → M) x ∘ Fin.castAdd 0) ∘
        fun j : Fin k ↦ if j = i then Sum.inr (0 : Fin 1) else Sum.inl j) =
        Function.update v i x := by
      funext j
      by_cases hj : j = i
      · subst hj
        simp [Fin.snoc]
      · simp [hj]
    rw [hsub, hv]
    exact ih (Function.update v i x)

/-- The free-variable support `φ.toFormula.freeVarSet` coincides with `φ.freeVars`. -/
theorem freeVarSet_toFormula (φ : FinVarFormula L k) :
    φ.toFormula.freeVarSet = (φ.freeVars : Set (Fin k)) := by
  induction φ with
  | falsum => simp
  | equal t₁ t₂ => simp [t₁.coe_varFinset, t₂.coe_varFinset]
  | rel R ts => simp [fun r ↦ (ts r).coe_varFinset]
  | imp _ _ ihφ ihψ => simp [ihφ, ihψ]
  | all i φ ih =>
    ext j
    simp only [toFormula_all, BoundedFormula.freeVarSet_all, BoundedFormula.freeVarSet_relabel,
      Set.mem_preimage, Set.mem_image, ih, Finset.mem_coe, freeVars_all, Finset.mem_erase]
    constructor
    · rintro ⟨a, ha, h⟩
      by_cases hai : a = i
      · simp [hai] at h
      · simp only [hai, ↓reduceIte, Sum.inl.injEq] at h
        subst h
        exact ⟨hai, ha⟩
    · rintro ⟨hji, hj⟩
      exact ⟨j, hj, by simp [hji]⟩

/-- The free-variable support of `φ.toFormula` is contained in `φ.freeVars`. -/
theorem freeVarSet_toFormula_subset (φ : FinVarFormula L k) :
    φ.toFormula.freeVarSet ⊆ (φ.freeVars : Set (Fin k)) :=
  (freeVarSet_toFormula φ).subset

/-- `φ.toFormula.freeVarFinset` coincides with `φ.freeVars`. -/
theorem freeVarFinset_toFormula (φ : FinVarFormula L k) :
    φ.toFormula.freeVarFinset = φ.freeVars := by
  rw [← Finset.coe_inj, BoundedFormula.coe_freeVarFinset, freeVarSet_toFormula]

end StandardTranslation

end FinVarFormula

/-! ### Finite-variable finitary sentences -/

/-- A finitary `k`-variable sentence: a `FinVarFormula L k` with no free variables. -/
abbrev FinVarSentence (L : Language.{u, v}) (k : ℕ) : Type (max u v) :=
  {φ : FinVarFormula L k // φ.freeVars = ∅}

namespace FinVarSentence

section Operations

variable {L : Language.{u, v}} {k : ℕ}

/-- Negation of a `FinVarSentence`. -/
@[expose] protected def not (φ : FinVarSentence L k) : FinVarSentence L k :=
  ⟨φ.1.not, by simp [φ.2]⟩

/-- Implication of two `FinVarSentence`s. -/
@[expose] protected def imp (φ ψ : FinVarSentence L k) : FinVarSentence L k :=
  ⟨φ.1.imp ψ.1, by simp [φ.2, ψ.2]⟩

/-- Biconditional of two `FinVarSentence`s. -/
@[expose] protected def iff (φ ψ : FinVarSentence L k) : FinVarSentence L k :=
  ⟨φ.1.iff ψ.1, by simp [φ.2, ψ.2]⟩

instance : Bot (FinVarSentence L k) := ⟨⟨⊥, rfl⟩⟩

instance : Top (FinVarSentence L k) := ⟨⟨⊤, by simp⟩⟩

instance : Inhabited (FinVarSentence L k) := ⟨⊥⟩

instance : Min (FinVarSentence L k) := ⟨fun φ ψ ↦ ⟨φ.1 ⊓ ψ.1, by simp [φ.2, ψ.2]⟩⟩

instance : Max (FinVarSentence L k) := ⟨fun φ ψ ↦ ⟨φ.1 ⊔ ψ.1, by simp [φ.2, ψ.2]⟩⟩

/-- For a `FinVarSentence φ`, its translated formula has empty `freeVarFinset`. -/
theorem isEmpty_freeVarFinset_toFormula (φ : FinVarSentence L k) :
    IsEmpty φ.1.toFormula.freeVarFinset := by
  refine ⟨fun a ↦ ?_⟩
  have hmem : (a : Fin k) ∈ φ.1.toFormula.freeVarSet := by
    rw [← BoundedFormula.coe_freeVarFinset]
    exact a.2
  have hmem' := φ.1.freeVarSet_toFormula_subset hmem
  rw [φ.2] at hmem'
  exact Finset.notMem_empty _ hmem'

/-- Standard translation of a `FinVarSentence L k` to a Mathlib first-order sentence `L.Sentence`,
defined by restricting free variables to `Empty` so it works identically on empty structures. -/
@[expose] def toSentence (φ : FinVarSentence L k) : L.Sentence :=
  φ.1.toFormula.restrictFreeVar fun a ↦ (isEmpty_freeVarFinset_toFormula φ).elim a

/-- Definitional characterization of `FinVarSentence.toSentence`. -/
theorem toSentence_def (φ : FinVarSentence L k) :
    φ.toSentence =
      φ.1.toFormula.restrictFreeVar fun a ↦ (isEmpty_freeVarFinset_toFormula φ).elim a := rfl

private lemma restrictFreeVar_eq_of_eq {α β : Type*} [DecidableEq α] {n : ℕ}
    {φ ψ : L.BoundedFormula α n} (h : φ = ψ)
    (hφ : IsEmpty φ.freeVarFinset) (f : φ.freeVarFinset → β) (g : ψ.freeVarFinset → β) :
    φ.restrictFreeVar f = ψ.restrictFreeVar g := by
  subst h
  exact congrArg φ.restrictFreeVar (funext fun a ↦ hφ.elim a)

@[simp] theorem toSentence_bot : (⊥ : FinVarSentence L k).toSentence = ⊥ := rfl

@[simp] theorem toSentence_not (φ : FinVarSentence L k) :
    φ.not.toSentence = φ.toSentence.not := by
  rw [toSentence_def, toSentence_def]
  have h1 := restrictFreeVar_eq_of_eq (β := Empty) (FinVarFormula.toFormula_not φ.1)
    (isEmpty_freeVarFinset_toFormula φ.not)
    (fun a ↦ (isEmpty_freeVarFinset_toFormula φ.not).elim a)
    (fun a ↦ (isEmpty_freeVarFinset_toFormula φ).elim
      ⟨a.1, by simpa [BoundedFormula.not] using a.2⟩)
  refine h1.trans ?_
  dsimp only [Formula.not, BoundedFormula.not, BoundedFormula.restrictFreeVar]
  congr 1

@[simp] theorem toSentence_top : (⊤ : FinVarSentence L k).toSentence = ⊤ := by
  change (FinVarSentence.not (⊥ : FinVarSentence L k)).toSentence = (⊥ : L.Sentence).not
  rw [toSentence_not, toSentence_bot]

@[simp] theorem toSentence_imp (φ ψ : FinVarSentence L k) :
    (φ.imp ψ).toSentence = φ.toSentence.imp ψ.toSentence := by
  rw [toSentence_def, toSentence_def, toSentence_def]
  have hbot : IsEmpty (φ.1.toFormula.imp ψ.1.toFormula).freeVarFinset := by
    refine ⟨fun a ↦ ?_⟩
    have ha : (a : Fin k) ∈ φ.1.toFormula.freeVarFinset ∪ ψ.1.toFormula.freeVarFinset := a.2
    rcases Finset.mem_union.mp ha with h1 | h2
    · exact (isEmpty_freeVarFinset_toFormula φ).elim ⟨a, h1⟩
    · exact (isEmpty_freeVarFinset_toFormula ψ).elim ⟨a, h2⟩
  have h1 := restrictFreeVar_eq_of_eq (β := Empty) (FinVarFormula.toFormula_imp φ.1 ψ.1)
    (isEmpty_freeVarFinset_toFormula (φ.imp ψ))
    (fun a ↦ (isEmpty_freeVarFinset_toFormula (φ.imp ψ)).elim a)
    (fun a ↦ hbot.elim a)
  refine h1.trans ?_
  dsimp only [BoundedFormula.restrictFreeVar]
  congr 1

@[simp] theorem toSentence_inf (φ ψ : FinVarSentence L k) :
    (φ ⊓ ψ).toSentence = φ.toSentence ⊓ ψ.toSentence := by
  change (φ.imp ψ.not).not.toSentence = (φ.toSentence.imp ψ.toSentence.not).not
  rw [toSentence_not, toSentence_imp, toSentence_not]

@[simp] theorem toSentence_sup (φ ψ : FinVarSentence L k) :
    (φ ⊔ ψ).toSentence = φ.toSentence ⊔ ψ.toSentence := by
  change (φ.not.imp ψ).toSentence = φ.toSentence.not.imp ψ.toSentence
  rw [toSentence_imp, toSentence_not]

@[simp] theorem toSentence_iff (φ ψ : FinVarSentence L k) :
    (φ.iff ψ).toSentence = φ.toSentence.iff ψ.toSentence := by
  change ((φ.imp ψ) ⊓ (ψ.imp φ)).toSentence =
    (φ.toSentence.imp ψ.toSentence) ⊓ (ψ.toSentence.imp φ.toSentence)
  rw [toSentence_inf, toSentence_imp, toSentence_imp]

/-- Satisfaction of a `FinVarSentence L k` in an `L`-structure `M` (including empty carriers). -/
@[expose] def Realize (φ : FinVarSentence L k) (M : Type w) [L.Structure M] : Prop :=
  M ⊨ φ.toSentence

/-- Definitional unfolding of `FinVarSentence.Realize`. -/
theorem realize_def (φ : FinVarSentence L k) (M : Type w) [L.Structure M] :
    φ.Realize M ↔ M ⊨ φ.toSentence := Iff.rfl

@[simp] theorem realize_bot (M : Type w) [L.Structure M] :
    (⊥ : FinVarSentence L k).Realize M ↔ False := by
  simp [realize_def]

@[simp] theorem realize_top (M : Type w) [L.Structure M] :
    (⊤ : FinVarSentence L k).Realize M ↔ True := by
  simp [realize_def]

@[simp] theorem realize_not (φ : FinVarSentence L k) (M : Type w) [L.Structure M] :
    φ.not.Realize M ↔ ¬ φ.Realize M := by
  simp [realize_def]

@[simp] theorem realize_imp (φ ψ : FinVarSentence L k) (M : Type w) [L.Structure M] :
    (φ.imp ψ).Realize M ↔ (φ.Realize M → ψ.Realize M) := by
  simp [realize_def]

@[simp] theorem realize_inf (φ ψ : FinVarSentence L k) (M : Type w) [L.Structure M] :
    (φ ⊓ ψ).Realize M ↔ φ.Realize M ∧ ψ.Realize M := by
  simp [realize_def]

@[simp] theorem realize_sup (φ ψ : FinVarSentence L k) (M : Type w) [L.Structure M] :
    (φ ⊔ ψ).Realize M ↔ φ.Realize M ∨ ψ.Realize M := by
  simp [realize_def]

@[simp] theorem realize_iff (φ ψ : FinVarSentence L k) (M : Type w) [L.Structure M] :
    (φ.iff ψ).Realize M ↔ (φ.Realize M ↔ ψ.Realize M) := by
  simp [realize_def]

/-- For any valuation `v : Fin k → M`, sentence realization `φ.Realize M` agrees with formula
realization `φ.1.Realize v`. -/
theorem realize_iff_formula (φ : FinVarSentence L k) {M : Type w} [L.Structure M]
    (v : Fin k → M) : φ.Realize M ↔ φ.1.Realize v := by
  rw [realize_def, Sentence.Realize, Formula.Realize, toSentence_def,
    BoundedFormula.realize_restrictFreeVar v fun a ↦
      (isEmpty_freeVarFinset_toFormula φ).elim a]
  exact φ.1.toFormula_realize v

/-- Embed a `FinVarSentence L m` into `FinVarSentence L n` along `h : m ≤ n`. -/
@[expose] def castLE {m n : ℕ} (h : m ≤ n) (φ : FinVarSentence L m) : FinVarSentence L n :=
  ⟨φ.1.castLE h, FinVarFormula.freeVars_castLE_eq_empty h φ.2⟩

/-- Definitional unfolding of `FinVarSentence.castLE`. -/
theorem castLE_def {m n : ℕ} (h : m ≤ n) (φ : FinVarSentence L m) :
    (φ.castLE h).1 = φ.1.castLE h := rfl

@[simp] theorem coe_castLE {m n : ℕ} (h : m ≤ n) (φ : FinVarSentence L m) :
    ((φ.castLE h : FinVarSentence L n) : FinVarFormula L n) = φ.1.castLE h := rfl

/-- In an empty `L`-structure, a closed term yields a contradiction. -/
theorem closed_term_contradiction {M : Type w} [L.Structure M] [IsEmpty M]
    {m : ℕ} (t : L.Term (Fin m)) (ht : t.varFinset = ∅) : False := by
  let t₀ : L.Term Empty := t.restrictVar fun a ↦ by
    exfalso
    have ha : (a : Fin m) ∈ (∅ : Finset (Fin m)) := ht ▸ a.2
    exact Finset.notMem_empty _ ha
  exact isEmptyElim (Term.realize (M := M) Empty.elim t₀)

private lemma realize_rel_zero_toSentence {M : Type w} [L.Structure M]
    (R : L.Relations 0) (ts : Fin 0 → L.Term (Fin k))
    (h : (FinVarFormula.rel R ts).freeVars = ∅) :
    Realize ⟨.rel R ts, h⟩ M ↔ Structure.RelMap R (Fin.elim0 : Fin 0 → M) := by
  rw [realize_def, Sentence.Realize, Formula.Realize, toSentence_def]
  dsimp only [FinVarFormula.toFormula_rel, Relations.formula, Relations.boundedFormula,
    BoundedFormula.restrictFreeVar, BoundedFormula.Realize]
  exact iff_of_eq (congrArg (Structure.RelMap R) (funext fun r ↦ r.elim0))

private lemma castLE_realize_isEmpty {m n : ℕ} (h : m ≤ n) {M : Type w} [L.Structure M]
    [IsEmpty M] (ψ : FinVarFormula L m) (hψ : ψ.freeVars = ∅) :
    Realize ⟨ψ.castLE h, FinVarFormula.freeVars_castLE_eq_empty h hψ⟩ M ↔
      Realize ⟨ψ, hψ⟩ M := by
  induction ψ with
  | falsum =>
    rw [realize_def, realize_def, Sentence.Realize, Sentence.Realize, Formula.Realize,
      Formula.Realize, toSentence_def, toSentence_def]
    rfl
  | equal t₁ _ =>
    simp only [FinVarFormula.freeVars_equal, Finset.union_eq_empty] at hψ
    exact False.elim (closed_term_contradiction (M := M) t₁ hψ.1)
  | rel R ts =>
    rename_i l
    cases l with
    | zero =>
      have hL : (⟨(FinVarFormula.rel R ts).castLE h,
          FinVarFormula.freeVars_castLE_eq_empty h hψ⟩ : FinVarSentence L n) =
          ⟨.rel R fun r ↦ (ts r).relabel (Fin.castLE h), by simp⟩ := rfl
      rw [hL, realize_rel_zero_toSentence, realize_rel_zero_toSentence]
    | succ l' =>
      have ht0 : (ts 0).varFinset = ∅ := by
        simp only [FinVarFormula.freeVars_rel, Finset.eq_empty_iff_forall_notMem,
          Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists] at hψ
        exact Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hψ x 0 hx
      exact False.elim (closed_term_contradiction (M := M) (ts 0) ht0)
  | imp ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [FinVarFormula.freeVars_imp, Finset.union_eq_empty] at hψ
    have hL : (⟨(ψ₁.imp ψ₂).castLE h, FinVarFormula.freeVars_castLE_eq_empty h (by
        simp [hψ.1, hψ.2])⟩ : FinVarSentence L n) =
        FinVarSentence.imp ⟨ψ₁.castLE h, FinVarFormula.freeVars_castLE_eq_empty h hψ.1⟩
          ⟨ψ₂.castLE h, FinVarFormula.freeVars_castLE_eq_empty h hψ.2⟩ := rfl
    have hR : (⟨ψ₁.imp ψ₂, by simp [hψ.1, hψ.2]⟩ : FinVarSentence L m) =
        FinVarSentence.imp ⟨ψ₁, hψ.1⟩ ⟨ψ₂, hψ.2⟩ := rfl
    rw [hL, hR, realize_imp, realize_imp]
    exact imp_congr (ih₁ hψ.1) (ih₂ hψ.2)
  | all i θ =>
    rw [realize_def, realize_def, Sentence.Realize, Sentence.Realize, Formula.Realize,
      Formula.Realize, toSentence_def, toSentence_def]
    simp only [FinVarFormula.castLE_all, FinVarFormula.toFormula_all,
      BoundedFormula.restrictFreeVar, BoundedFormula.realize_all]
    exact iff_of_true (fun x ↦ isEmptyElim x) (fun x ↦ isEmptyElim x)

/-- Casting a `FinVarSentence` to a larger variable budget preserves satisfaction in every
structure (including empty structures). -/
@[simp] theorem realize_castLE {m n : ℕ} (h : m ≤ n) (φ : FinVarSentence L m)
    (M : Type w) [L.Structure M] : (φ.castLE h).Realize M ↔ φ.Realize M := by
  by_cases hM : Nonempty M
  · let v : Fin n → M := fun _ ↦ Classical.choice hM
    rw [realize_iff_formula (φ.castLE h) v, realize_iff_formula φ (v ∘ Fin.castLE h),
      castLE_def, FinVarFormula.realize_castLE]
  · have : IsEmpty M := not_nonempty_iff.mp hM
    exact castLE_realize_isEmpty h φ.1 φ.2

end Operations

end FinVarSentence

/-! ### Isomorphism invariance for finitary finite-variable syntax -/

namespace StrongHomClass

variable {L : Language.{u, v}} {k : ℕ}
variable {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
variable {F : Type*} [EquivLike F M N] [StrongHomClass L F M N] (g : F)

/-- Isomorphisms preserve realization of `FinVarFormula`s under transported valuations. -/
@[simp] theorem realize_finVarFormula (φ : FinVarFormula L k) {v : Fin k → M} :
    φ.Realize (g ∘ v) ↔ φ.Realize v := by
  induction φ generalizing v with
  | falsum => rfl
  | equal t₁ t₂ =>
    simp only [FinVarFormula.realize_equal, HomClass.realize_term, EmbeddingLike.apply_eq_iff_eq g]
  | rel R ts =>
    simp only [FinVarFormula.realize_rel, HomClass.realize_term]
    exact _root_.FirstOrder.Language.StrongHomClass.map_rel g R _
  | imp φ ψ ihφ ihψ => simp only [FinVarFormula.realize_imp, ihφ, ihψ]
  | all i φ ih =>
    simp only [FinVarFormula.realize_all]
    refine (EquivLike.surjective g).forall.trans (forall_congr' fun x ↦ ?_)
    have hcomp : Function.update (g ∘ v) i (g x) = g ∘ Function.update v i x := by
      funext j
      by_cases hj : j = i
      · simp [hj]
      · simp [hj]
    rw [hcomp, ih]

include g in
/-- Isomorphic structures satisfy the same finitary `k`-variable sentences. -/
theorem realize_finVarSentence (φ : FinVarSentence L k) : φ.Realize M ↔ φ.Realize N := by
  rw [FinVarSentence.realize_def, FinVarSentence.realize_def]
  exact _root_.FirstOrder.Language.StrongHomClass.realize_sentence g φ.toSentence

end StrongHomClass

/-! ### $FO^k$-equivalence and distinguishability -/

section Equivalence

variable {L : Language.{u, v}}

/-- Two `L`-structures `M` and `N` are `FO^k`-equivalent (`FinVarEquiv L k M N`) when they satisfy
the exact same `k`-variable finitary sentences. -/
@[expose] def FinVarEquiv (L : Language.{u, v}) (k : ℕ) (M : Type w) (N : Type w')
    [L.Structure M] [L.Structure N] : Prop :=
  ∀ φ : FinVarSentence L k, φ.Realize M ↔ φ.Realize N

/-- Definitional unfolding of `FinVarEquiv`. -/
theorem finVarEquiv_def (k : ℕ) (M : Type w) (N : Type w') [L.Structure M] [L.Structure N] :
    FinVarEquiv L k M N = ∀ φ : FinVarSentence L k, φ.Realize M ↔ φ.Realize N := rfl

/-- Characterization of `FinVarEquiv` as pointwise agreement on `FinVarSentence L k`. -/
@[grind =] theorem finVarEquiv_iff {k : ℕ} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] :
    FinVarEquiv L k M N ↔ ∀ φ : FinVarSentence L k, φ.Realize M ↔ φ.Realize N := Iff.rfl

namespace FinVarEquiv

/-- `FO^k`-equivalence is reflexive. -/
@[refl] theorem refl (k : ℕ) (M : Type w) [L.Structure M] : FinVarEquiv L k M M :=
  fun _ ↦ Iff.rfl

section Operations

variable {M : Type w} {N : Type w'} {P : Type w''}
variable [L.Structure M] [L.Structure N] [L.Structure P]

/-- `FO^k`-equivalence is symmetric across universes. -/
@[symm] theorem symm {k : ℕ} (h : FinVarEquiv L k M N) : FinVarEquiv L k N M :=
  fun φ ↦ (h φ).symm

/-- `FO^k`-equivalence is transitive across universes. -/
@[trans] theorem trans {k : ℕ} (h₁ : FinVarEquiv L k M N) (h₂ : FinVarEquiv L k N P) :
    FinVarEquiv L k M P :=
  fun φ ↦ (h₁ φ).trans (h₂ φ)

/-- `FO^k`-equivalence is downward monotone in the variable budget `k`. -/
theorem mono {m n : ℕ} (h : m ≤ n) (hEquiv : FinVarEquiv L n M N) : FinVarEquiv L m M N :=
  fun φ ↦ by
    have hcast := hEquiv (φ.castLE h)
    rwa [FinVarSentence.realize_castLE, FinVarSentence.realize_castLE] at hcast

end Operations

end FinVarEquiv

/-- Isomorphic `L`-structures are `FO^k`-equivalent for every `k`. -/
theorem Equiv.finVarEquiv {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (e : M ≃[L] N) (k : ℕ) : FinVarEquiv L k M N :=
  fun φ ↦ StrongHomClass.realize_finVarSentence e φ

/-- Two `L`-structures `M` and `N` are `FO^k`-distinguishable when some `k`-variable finitary
sentence holds in `M` and fails in `N`. -/
@[expose] def FinVarDistinguishable (L : Language.{u, v}) (k : ℕ) (M : Type w) (N : Type w')
    [L.Structure M] [L.Structure N] : Prop :=
  ∃ φ : FinVarSentence L k, φ.Realize M ∧ ¬ φ.Realize N

/-- Definitional unfolding of `FinVarDistinguishable`. -/
theorem finVarDistinguishable_def (k : ℕ) (M : Type w) (N : Type w')
    [L.Structure M] [L.Structure N] :
    FinVarDistinguishable L k M N =
      ∃ φ : FinVarSentence L k, φ.Realize M ∧ ¬ φ.Realize N := rfl

/-- Characterization of `FinVarDistinguishable` as existence of a separating `FinVarSentence`. -/
@[grind =] theorem finVarDistinguishable_iff {k : ℕ} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] :
    FinVarDistinguishable L k M N ↔
      ∃ φ : FinVarSentence L k, φ.Realize M ∧ ¬ φ.Realize N := Iff.rfl

namespace FinVarDistinguishable

variable {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]

/-- `FO^k`-distinguishability is symmetric via syntactic negation. -/
@[symm] theorem symm {k : ℕ} (h : FinVarDistinguishable L k M N) :
    FinVarDistinguishable L k N M := by
  rcases h with ⟨φ, hM, hN⟩
  exact ⟨φ.not, by simpa using hN, by simpa using hM⟩

/-- `FO^k`-distinguishability is upward monotone in the variable budget `k`. -/
theorem mono {m n : ℕ} (h : m ≤ n) (hDist : FinVarDistinguishable L m M N) :
    FinVarDistinguishable L n M N := by
  rcases hDist with ⟨φ, hM, hN⟩
  exact ⟨φ.castLE h, (FinVarSentence.realize_castLE h φ M).mpr hM,
    fun hn ↦ hN ((FinVarSentence.realize_castLE h φ N).mp hn)⟩

end FinVarDistinguishable

/-- Two `L`-structures fail to be `FO^k`-distinguishable iff they are `FO^k`-equivalent. -/
theorem not_finVarDistinguishable_iff_finVarEquiv {k : ℕ} (M : Type w) (N : Type w')
    [L.Structure M] [L.Structure N] :
    ¬ FinVarDistinguishable L k M N ↔ FinVarEquiv L k M N := by
  constructor
  · intro h φ
    constructor
    · intro hM
      by_contra hN
      exact h ⟨φ, hM, hN⟩
    · intro hN
      by_contra hM
      exact h ⟨φ.not, by simpa using hM, by simpa using hN⟩
  · rintro h ⟨φ, hM, hN⟩
    exact hN ((h φ).mp hM)

end Equivalence

/-! ### Nontrivial `Fin 2` witnesses separating `FinVarEquiv` and `FinVarDistinguishable` -/

section NontrivialWitnesses

private lemma realize_graph_one_var_bot_iff_top (φ : FinVarFormula Language.graph 1)
    (v₁ v₂ : Fin 1 → Fin 2) :
    @FinVarFormula.Realize Language.graph 1 (Fin 2) (⊥ : SimpleGraph (Fin 2)).structure φ v₁ ↔
      @FinVarFormula.Realize Language.graph 1 (Fin 2) (⊤ : SimpleGraph (Fin 2)).structure φ v₂ := by
  induction φ generalizing v₁ v₂ with
  | falsum => rfl
  | equal t₁ t₂ =>
    cases t₁ with
    | var i =>
      cases t₂ with
      | var j =>
        rw [Fin.eq_zero i, Fin.eq_zero j]
        simp
      | func f _ => exact isEmptyElim f
    | func f _ => exact isEmptyElim f
  | rel R ts =>
    cases R with
    | adj =>
      have harg : ∀ (V : Type) (G : SimpleGraph V) (v : Fin 1 → V)
          (ts' : Fin 2 → Language.graph.Term (Fin 1)),
          ¬ @Structure.RelMap Language.graph V G.structure 2 Language.adj
            (fun r ↦ @Term.realize Language.graph V G.structure (Fin 1) v (ts' r)) := by
        intro V G v ts' hrel
        have h0 : ∃ a, ts' 0 = .var a := by
          cases hts : ts' 0 with
          | var a => exact ⟨a, rfl⟩
          | func f _ => exact isEmptyElim f
        have h1 : ∃ b, ts' 1 = .var b := by
          cases hts : ts' 1 with
          | var b => exact ⟨b, rfl⟩
          | func f _ => exact isEmptyElim f
        rcases h0 with ⟨a, ha⟩
        rcases h1 with ⟨b, hb⟩
        rw [Fin.eq_zero a] at ha
        rw [Fin.eq_zero b] at hb
        have hrel' : G.Adj (v 0) (v 0) := by
          have := hrel
          change G.Adj (@Term.realize Language.graph V G.structure (Fin 1) v (ts' 0))
            (@Term.realize Language.graph V G.structure (Fin 1) v (ts' 1)) at this
          simp [ha, hb] at this
        exact G.loopless.irrefl (v 0) hrel'
      exact iff_of_false (harg _ ⊥ v₁ ts) (harg _ ⊤ v₂ ts)
  | imp φ ψ ihφ ihψ =>
    exact imp_congr (ihφ v₁ v₂) (ihψ v₁ v₂)
  | all i φ ih =>
    simp only [FinVarFormula.realize_all]
    exact ⟨fun h x ↦ (ih (Function.update v₁ i 0) (Function.update v₂ i x)).mp (h 0),
      fun h x ↦ (ih (Function.update v₁ i x) (Function.update v₂ i 0)).mpr (h 0)⟩

/-- Over `Language.graph`, the empty and complete graphs on `Fin 2` are `FO^1`-equivalent (and
hence not `FO^1`-distinguishable). -/
theorem finVarEquiv_one_bot_top_fin_two :
    @FinVarEquiv Language.graph 1 (Fin 2) (Fin 2)
      (⊥ : SimpleGraph (Fin 2)).structure (⊤ : SimpleGraph (Fin 2)).structure := by
  intro φ
  let _ := (⊥ : SimpleGraph (Fin 2)).structure
  let _ := (⊤ : SimpleGraph (Fin 2)).structure
  rw [@FinVarSentence.realize_iff_formula Language.graph 1 φ (Fin 2)
      (⊥ : SimpleGraph (Fin 2)).structure (fun _ ↦ 0),
    @FinVarSentence.realize_iff_formula Language.graph 1 φ (Fin 2)
      (⊤ : SimpleGraph (Fin 2)).structure (fun _ ↦ 0)]
  exact realize_graph_one_var_bot_iff_top φ.1 _ _

/-- Over `Language.graph`, the complete and empty graphs on `Fin 2` are `FO^2`-distinguishable via
$\exists x_0 \exists x_1\, \mathrm{adj}(x_0, x_1)$. -/
theorem finVarDistinguishable_two_bot_top_fin_two :
    @FinVarDistinguishable Language.graph 2 (Fin 2) (Fin 2)
      (⊤ : SimpleGraph (Fin 2)).structure (⊥ : SimpleGraph (Fin 2)).structure := by
  let hasEdgeFormula : FinVarFormula Language.graph 2 :=
    FinVarFormula.ex 0 (FinVarFormula.ex 1 (FinVarFormula.rel Language.adj ![.var 0, .var 1]))
  let hasEdgeSentence : FinVarSentence Language.graph 2 := ⟨hasEdgeFormula, by
    ext x
    match x with
    | 0 => simp [hasEdgeFormula]
    | 1 => simp [hasEdgeFormula]⟩
  refine ⟨hasEdgeSentence, ?_, ?_⟩
  · rw [(@FinVarSentence.realize_iff_formula Language.graph 2 hasEdgeSentence (Fin 2)
        (⊤ : SimpleGraph (Fin 2)).structure (fun _ ↦ 0))]
    let _ := (⊤ : SimpleGraph (Fin 2)).structure
    simp only [hasEdgeSentence, hasEdgeFormula, FinVarFormula.realize_ex, FinVarFormula.realize_rel]
    refine ⟨0, 1, ?_⟩
    change (⊤ : SimpleGraph (Fin 2)).Adj _ _
    simp
  · rw [(@FinVarSentence.realize_iff_formula Language.graph 2 hasEdgeSentence (Fin 2)
        (⊥ : SimpleGraph (Fin 2)).structure (fun _ ↦ 0))]
    let _ := (⊥ : SimpleGraph (Fin 2)).structure
    simp only [hasEdgeSentence, hasEdgeFormula, FinVarFormula.realize_ex, FinVarFormula.realize_rel]
    rintro ⟨x, y, hxy⟩
    change (⊥ : SimpleGraph (Fin 2)).Adj _ _ at hxy
    simp at hxy

/-- Nontrivial `Fin 2` separation witness for finite-variable equivalence and distinguishability:
on `Fin 2`, `⊥` and `⊤` are not `FO^1`-distinguishable (`FinVarEquiv 1`), yet are
`FO^2`-distinguishable. -/
theorem exists_finVarDistinguishable_separation_fin_two :
    Nontrivial (Fin 2) ∧
      @FinVarEquiv Language.graph 1 (Fin 2) (Fin 2)
        (⊥ : SimpleGraph (Fin 2)).structure (⊤ : SimpleGraph (Fin 2)).structure ∧
      ¬ @FinVarDistinguishable Language.graph 1 (Fin 2) (Fin 2)
        (⊥ : SimpleGraph (Fin 2)).structure (⊤ : SimpleGraph (Fin 2)).structure ∧
      @FinVarDistinguishable Language.graph 2 (Fin 2) (Fin 2)
        (⊤ : SimpleGraph (Fin 2)).structure (⊥ : SimpleGraph (Fin 2)).structure :=
  ⟨inferInstance, finVarEquiv_one_bot_top_fin_two,
    (@not_finVarDistinguishable_iff_finVarEquiv Language.graph 1 (Fin 2) (Fin 2)
      (⊥ : SimpleGraph (Fin 2)).structure (⊤ : SimpleGraph (Fin 2)).structure).mpr
      finVarEquiv_one_bot_top_fin_two,
    finVarDistinguishable_two_bot_top_fin_two⟩

end NontrivialWitnesses

end PaperLib.FirstOrder.Language
