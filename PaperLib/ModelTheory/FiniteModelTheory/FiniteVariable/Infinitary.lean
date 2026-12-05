module

public import PaperLib.ModelTheory.FiniteModelTheory.FiniteVariable.Syntax
public import TauCeti.ModelTheory.Infinitary.Equiv

/-!
# Infinitary Finite-Variable Logic ($L_{\infty\omega}^k$) and Partial Evaluation

This module defines infinitary finite-variable formulas (`FinVarInfFormula`) and sentences
(`FinVarInfSentence`) of `L_{∞ω}^k`, their free-variable supports, Tarskian realization, slot
weakening `castLE`, embedding from `FO^k`, standard translation into `TauCeti`'s `L.SentenceInf ι`,
partial evaluation `RealizeAt` under `Fin k → Option M` (needed for pebble back-and-forth games on
arbitrary including empty structures), isomorphism invariance, and `FinVarInfEquiv`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `PaperLib.FirstOrder.Language.FinVarInfFormula`,
  `PaperLib.FirstOrder.Language.FinVarInfFormula.freeVarSet`,
  `PaperLib.FirstOrder.Language.FinVarInfFormula.Realize`,
  `PaperLib.FirstOrder.Language.FinVarInfFormula.castLE`,
  `PaperLib.FirstOrder.Language.FinVarInfFormula.ofFinVarFormula`: syntax, free-variable support,
  realization, weakening, and finitary embedding for `L_{∞ω}^k`.
- `PaperLib.FirstOrder.Language.Term.evalOption`,
  `PaperLib.FirstOrder.Language.FinVarInfFormula.RealizeAt`: partial term and formula evaluation
  under partial pebble assignments `Fin k → Option M`.
- `PaperLib.FirstOrder.Language.FinVarInfSentence`,
  `PaperLib.FirstOrder.Language.FinVarInfSentence.toSentenceInf`,
  `PaperLib.FirstOrder.Language.FinVarInfSentence.Realize`,
  `PaperLib.FirstOrder.Language.FinVarInfSentence.realize_iff_formula`,
  `PaperLib.FirstOrder.Language.FinVarInfSentence.realize_iff_realizeAt_none`,
  `PaperLib.FirstOrder.Language.FinVarInfSentence.ofFinVarSentence`: infinitary `k`-variable
  sentences, standard translation, satisfaction on arbitrary carriers, and embedding from
  `FinVarSentence`.
- `PaperLib.FirstOrder.Language.FinVarInfEquiv`,
  `PaperLib.FirstOrder.Language.Equiv.finVarInfEquiv`: `L_{∞ω}^k`-equivalence across universes
  and carriers.

## References

- P. G. Kolaitis and M. Y. Vardi (1992), *Infinitary logics and 0–1 laws*, Information and
  Computation **98**(2), 258–294, `doi:10.1016/0890-5401(92)90021-7`.
- J. Barwise (1977), *On Moschovakis closure ordinals*, Journal of Symbolic Logic **42**(2),
  292–296, `doi:10.2307/2272133`.
- M. Otto (1997), *Bounded Variable Logics and Counting*, Springer,
  `doi:10.1007/978-3-662-21676-7`.
- M. Grohe (1998), *Finite Variable Logics in Descriptive Complexity Theory*, Bulletin of Symbolic
  Logic **4**(4), 345–398, `doi:10.2307/420954`.
- L. Libkin (2004), *Elements of Finite Model Theory*, Springer,
  `doi:10.1007/978-3-662-07003-1`.
-/

public section

universe u v w w' w'' o

namespace PaperLib.FirstOrder.Language

open _root_.FirstOrder _root_.FirstOrder.Language

/-! ### Infinitary finite-variable formulas ($L_{\infty\omega}^k$) -/

/-- An infinitary finite-variable formula of `L_{∞ω}^k` with branching carrier `ι` and `k`
variable slots `Fin k`. -/
inductive FinVarInfFormula (L : Language.{u, v}) (ι : Type o) (k : ℕ) : Type (max u v o) where
  /-- Logical falsehood `⊥`. -/
  | falsum : FinVarInfFormula L ι k
  /-- Equality between two terms over `Fin k`. -/
  | equal (t₁ t₂ : L.Term (Fin k)) : FinVarInfFormula L ι k
  /-- An `l`-ary relation symbol applied to terms over `Fin k`. -/
  | rel {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (Fin k)) : FinVarInfFormula L ι k
  /-- Material implication `φ → ψ`. -/
  | imp (φ ψ : FinVarInfFormula L ι k) : FinVarInfFormula L ι k
  /-- Universal quantification over variable slot `i : Fin k`. -/
  | all (i : Fin k) (φ : FinVarInfFormula L ι k) : FinVarInfFormula L ι k
  /-- Infinitary disjunction indexed by `ι`. -/
  | iSup (φs : ι → FinVarInfFormula L ι k) : FinVarInfFormula L ι k
  /-- Infinitary conjunction indexed by `ι`. -/
  | iInf (φs : ι → FinVarInfFormula L ι k) : FinVarInfFormula L ι k

namespace FinVarInfFormula

section Connectives

variable {L : Language.{u, v}} {ι : Type o} {k : ℕ}

/-- Logical negation `φ.imp .falsum` in `FinVarInfFormula`. -/
@[expose, match_pattern]
protected def not (φ : FinVarInfFormula L ι k) : FinVarInfFormula L ι k := φ.imp .falsum

/-- Logical truth `FinVarInfFormula.not .falsum`. -/
@[expose]
protected def verum : FinVarInfFormula L ι k := FinVarInfFormula.not .falsum

instance : Bot (FinVarInfFormula L ι k) := ⟨.falsum⟩

instance : Top (FinVarInfFormula L ι k) := ⟨FinVarInfFormula.verum⟩

instance : Inhabited (FinVarInfFormula L ι k) := ⟨⊥⟩

instance : Min (FinVarInfFormula L ι k) := ⟨fun φ ψ ↦ (φ.imp ψ.not).not⟩

instance : Max (FinVarInfFormula L ι k) := ⟨fun φ ψ ↦ φ.not.imp ψ⟩

/-- Logical biconditional `(φ.imp ψ) ⊓ (ψ.imp φ)` in `FinVarInfFormula`. -/
@[expose]
protected def iff (φ ψ : FinVarInfFormula L ι k) : FinVarInfFormula L ι k := φ.imp ψ ⊓ ψ.imp φ

/-- Existential quantification over variable slot `i : Fin k` in `FinVarInfFormula`. -/
@[expose, match_pattern]
protected def ex (i : Fin k) (φ : FinVarInfFormula L ι k) : FinVarInfFormula L ι k :=
  (all i φ.not).not

/-- Definitional unfolding of `⊥` in `FinVarInfFormula`. -/
theorem bot_def : (⊥ : FinVarInfFormula L ι k) = falsum := rfl

/-- Definitional unfolding of `⊤` in `FinVarInfFormula`. -/
theorem top_def : (⊤ : FinVarInfFormula L ι k) = FinVarInfFormula.not falsum := rfl

/-- Definitional unfolding of `FinVarInfFormula.not`. -/
theorem not_def (φ : FinVarInfFormula L ι k) : φ.not = φ.imp falsum := rfl

/-- Definitional unfolding of `φ ⊓ ψ` in `FinVarInfFormula`. -/
theorem inf_def (φ ψ : FinVarInfFormula L ι k) : φ ⊓ ψ = (φ.imp ψ.not).not := rfl

/-- Definitional unfolding of `φ ⊔ ψ` in `FinVarInfFormula`. -/
theorem sup_def (φ ψ : FinVarInfFormula L ι k) : φ ⊔ ψ = φ.not.imp ψ := rfl

/-- Definitional unfolding of `FinVarInfFormula.iff`. -/
theorem iff_def (φ ψ : FinVarInfFormula L ι k) : φ.iff ψ = φ.imp ψ ⊓ ψ.imp φ := rfl

/-- Definitional unfolding of `FinVarInfFormula.ex`. -/
theorem ex_def (i : Fin k) (φ : FinVarInfFormula L ι k) : φ.ex i = (all i φ.not).not := rfl

end Connectives

section FreeVarSetAndRealize

variable {L : Language.{u, v}} {ι : Type o} {k : ℕ}

/-- The set of free variable slots `Fin k` occurring unbound in a `FinVarInfFormula`. -/
@[expose]
def freeVarSet : FinVarInfFormula L ι k → Set (Fin k)
  | falsum => ∅
  | equal t₁ t₂ => t₁.varSet ∪ t₂.varSet
  | rel _ ts => ⋃ r, (ts r).varSet
  | imp φ ψ => φ.freeVarSet ∪ ψ.freeVarSet
  | all i φ => φ.freeVarSet \ {i}
  | iSup φs => ⋃ idx, (φs idx).freeVarSet
  | iInf φs => ⋃ idx, (φs idx).freeVarSet

/-- Recursive characterization of `FinVarInfFormula.freeVarSet`. -/
theorem freeVarSet_def (φ : FinVarInfFormula L ι k) :
    φ.freeVarSet = match φ with
      | falsum => ∅ | equal t₁ t₂ => t₁.varSet ∪ t₂.varSet
      | rel _ ts => ⋃ r, (ts r).varSet
      | imp φ₁ φ₂ => φ₁.freeVarSet ∪ φ₂.freeVarSet | all i θ => θ.freeVarSet \ {i}
      | iSup φs => ⋃ idx, (φs idx).freeVarSet | iInf φs => ⋃ idx, (φs idx).freeVarSet := by
  cases φ <;> rfl

@[simp, grind =] theorem freeVarSet_falsum :
    (falsum : FinVarInfFormula L ι k).freeVarSet = ∅ := rfl

@[simp, grind =] theorem freeVarSet_bot :
    (⊥ : FinVarInfFormula L ι k).freeVarSet = ∅ := rfl

@[simp, grind =] theorem freeVarSet_equal (t₁ t₂ : L.Term (Fin k)) :
    (equal t₁ t₂ : FinVarInfFormula L ι k).freeVarSet = t₁.varSet ∪ t₂.varSet := rfl

@[simp, grind =] theorem freeVarSet_rel {l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.Term (Fin k)) :
    (rel R ts : FinVarInfFormula L ι k).freeVarSet = ⋃ r, (ts r).varSet := rfl

@[simp, grind =] theorem freeVarSet_imp (φ ψ : FinVarInfFormula L ι k) :
    (φ.imp ψ).freeVarSet = φ.freeVarSet ∪ ψ.freeVarSet := rfl

@[simp, grind =] theorem freeVarSet_all (i : Fin k) (φ : FinVarInfFormula L ι k) :
    (all i φ).freeVarSet = φ.freeVarSet \ {i} := rfl

@[simp, grind =] theorem freeVarSet_iSup (φs : ι → FinVarInfFormula L ι k) :
    (iSup φs).freeVarSet = ⋃ idx, (φs idx).freeVarSet := rfl

@[simp, grind =] theorem freeVarSet_iInf (φs : ι → FinVarInfFormula L ι k) :
    (iInf φs).freeVarSet = ⋃ idx, (φs idx).freeVarSet := rfl

@[simp, grind =] theorem freeVarSet_not (φ : FinVarInfFormula L ι k) :
    φ.not.freeVarSet = φ.freeVarSet := by
  simp [not_def]

@[simp, grind =] theorem freeVarSet_top :
    (⊤ : FinVarInfFormula L ι k).freeVarSet = ∅ := by
  simp [top_def]

@[simp, grind =] theorem freeVarSet_inf (φ ψ : FinVarInfFormula L ι k) :
    (φ ⊓ ψ).freeVarSet = φ.freeVarSet ∪ ψ.freeVarSet := by
  simp [inf_def]

@[simp, grind =] theorem freeVarSet_sup (φ ψ : FinVarInfFormula L ι k) :
    (φ ⊔ ψ).freeVarSet = φ.freeVarSet ∪ ψ.freeVarSet := by
  simp [sup_def]

@[simp, grind =] theorem freeVarSet_iff (φ ψ : FinVarInfFormula L ι k) :
    (φ.iff ψ).freeVarSet = φ.freeVarSet ∪ ψ.freeVarSet := by
  simp [iff_def, Set.union_comm ψ.freeVarSet]

@[simp, grind =] theorem freeVarSet_ex (i : Fin k) (φ : FinVarInfFormula L ι k) :
    (φ.ex i).freeVarSet = φ.freeVarSet \ {i} := by
  simp [ex_def]

/-- Tarskian realization of a `FinVarInfFormula L ι k` in an `L`-structure `M` under `v`. -/
@[expose]
def Realize {M : Type w} [L.Structure M] : FinVarInfFormula L ι k → (Fin k → M) → Prop
  | falsum, _ => False
  | equal t₁ t₂, v => t₁.realize v = t₂.realize v
  | rel R ts, v => Structure.RelMap R fun r ↦ (ts r).realize v
  | imp φ ψ, v => φ.Realize v → ψ.Realize v
  | all i φ, v => ∀ x : M, φ.Realize (Function.update v i x)
  | iSup φs, v => ∃ idx, (φs idx).Realize v
  | iInf φs, v => ∀ idx, (φs idx).Realize v

/-- Recursive characterization of `FinVarInfFormula.Realize`. -/
theorem realize_def {M : Type w} [L.Structure M] (φ : FinVarInfFormula L ι k) (v : Fin k → M) :
    φ.Realize v = match φ with
      | falsum => False | equal t₁ t₂ => t₁.realize v = t₂.realize v
      | rel R ts => Structure.RelMap R fun r ↦ (ts r).realize v
      | imp φ₁ φ₂ => φ₁.Realize v → φ₂.Realize v
      | all i θ => ∀ x : M, θ.Realize (Function.update v i x)
      | iSup φs => ∃ idx, (φs idx).Realize v
      | iInf φs => ∀ idx, (φs idx).Realize v := by
  cases φ <;> rfl

section RealizeLemmas

variable {M : Type w} [L.Structure M] {v : Fin k → M}

@[simp, grind =] theorem realize_falsum : (falsum : FinVarInfFormula L ι k).Realize v ↔ False :=
  Iff.rfl

@[simp, grind =] theorem realize_bot : (⊥ : FinVarInfFormula L ι k).Realize v ↔ False := Iff.rfl

@[simp, grind =] theorem realize_equal (t₁ t₂ : L.Term (Fin k)) :
    (equal t₁ t₂ : FinVarInfFormula L ι k).Realize v ↔ t₁.realize v = t₂.realize v := Iff.rfl

@[simp, grind =] theorem realize_rel {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (Fin k)) :
    (rel R ts : FinVarInfFormula L ι k).Realize v ↔ Structure.RelMap R fun r ↦ (ts r).realize v :=
  Iff.rfl

@[simp, grind =] theorem realize_imp (φ ψ : FinVarInfFormula L ι k) :
    (φ.imp ψ).Realize v ↔ (φ.Realize v → ψ.Realize v) := Iff.rfl

@[simp, grind =] theorem realize_all (i : Fin k) (φ : FinVarInfFormula L ι k) :
    (all i φ).Realize v ↔ ∀ x : M, φ.Realize (Function.update v i x) := Iff.rfl

@[simp, grind =] theorem realize_iSup (φs : ι → FinVarInfFormula L ι k) :
    (iSup φs).Realize v ↔ ∃ idx, (φs idx).Realize v := Iff.rfl

@[simp, grind =] theorem realize_iInf (φs : ι → FinVarInfFormula L ι k) :
    (iInf φs).Realize v ↔ ∀ idx, (φs idx).Realize v := Iff.rfl

@[simp, grind =] theorem realize_not (φ : FinVarInfFormula L ι k) :
    φ.not.Realize v ↔ ¬ φ.Realize v := Iff.rfl

@[simp, grind =] theorem realize_top : (⊤ : FinVarInfFormula L ι k).Realize v ↔ True := by
  simp [top_def]

@[simp, grind =] theorem realize_inf (φ ψ : FinVarInfFormula L ι k) :
    (φ ⊓ ψ).Realize v ↔ φ.Realize v ∧ ψ.Realize v := by
  simp [inf_def]

@[simp, grind =] theorem realize_sup (φ ψ : FinVarInfFormula L ι k) :
    (φ ⊔ ψ).Realize v ↔ φ.Realize v ∨ ψ.Realize v := by
  simp only [sup_def, realize_imp, realize_not]; tauto

@[simp, grind =] theorem realize_iff (φ ψ : FinVarInfFormula L ι k) :
    (φ.iff ψ).Realize v ↔ (φ.Realize v ↔ ψ.Realize v) := by
  simp [iff_def, _root_.iff_def]

@[simp, grind =] theorem realize_ex (i : Fin k) (φ : FinVarInfFormula L ι k) :
    (φ.ex i).Realize v ↔ ∃ x : M, φ.Realize (Function.update v i x) := by
  simp [ex_def]

/-- Valuation locality for `FinVarInfFormula`: two valuations agreeing on `φ.freeVarSet` realize
`φ` identically. -/
theorem realize_congr_freeVarSet {φ : FinVarInfFormula L ι k} {v v' : Fin k → M}
    (h : Set.EqOn v v' φ.freeVarSet) : φ.Realize v ↔ φ.Realize v' := by
  induction φ generalizing v v' with
  | falsum => rfl
  | equal t₁ t₂ =>
    simp only [freeVarSet_equal] at h
    simp [Term.realize_congr_varSet (h.mono Set.subset_union_left),
      Term.realize_congr_varSet (h.mono Set.subset_union_right)]
  | rel R ts =>
    simp only [freeVarSet_rel] at h
    have hts : (fun r ↦ (ts r).realize v) = fun r ↦ (ts r).realize v' :=
      funext fun r ↦
        Term.realize_congr_varSet (h.mono (Set.subset_iUnion (fun s ↦ (ts s).varSet) r))
    simp [hts]
  | imp φ ψ ihφ ihψ =>
    simp only [freeVarSet_imp] at h
    exact imp_congr (ihφ (h.mono Set.subset_union_left)) (ihψ (h.mono Set.subset_union_right))
  | all i φ ih =>
    simp only [freeVarSet_all] at h
    refine forall_congr' fun x ↦ ih fun j hj ↦ ?_
    by_cases hji : j = i
    · simp [hji]
    · simp [hji, h ⟨hj, hji⟩]
  | iSup φs ih =>
    simp only [freeVarSet_iSup] at h
    exact exists_congr fun idx ↦
      ih idx (h.mono (Set.subset_iUnion (fun j ↦ (φs j).freeVarSet) idx))
  | iInf φs ih =>
    simp only [freeVarSet_iInf] at h
    exact forall_congr' fun idx ↦
      ih idx (h.mono (Set.subset_iUnion (fun j ↦ (φs j).freeVarSet) idx))

end RealizeLemmas

end FreeVarSetAndRealize

section CastLEAndEmbed

variable {L : Language.{u, v}} {ι : Type o} {k m n : ℕ}

/-- Embed a `FinVarInfFormula L ι m` into `FinVarInfFormula L ι n` along `h : m ≤ n`. -/
@[expose]
def castLE (h : m ≤ n) : FinVarInfFormula L ι m → FinVarInfFormula L ι n
  | falsum => falsum
  | equal t₁ t₂ => equal (t₁.relabel (Fin.castLE h)) (t₂.relabel (Fin.castLE h))
  | rel R ts => rel R fun r ↦ (ts r).relabel (Fin.castLE h)
  | imp φ ψ => (φ.castLE h).imp (ψ.castLE h)
  | all i φ => all (Fin.castLE h i) (φ.castLE h)
  | iSup φs => iSup fun idx ↦ (φs idx).castLE h
  | iInf φs => iInf fun idx ↦ (φs idx).castLE h

/-- Recursive characterization of `FinVarInfFormula.castLE`. -/
theorem castLE_def (h : m ≤ n) (φ : FinVarInfFormula L ι m) :
    φ.castLE h = match φ with
      | falsum => falsum
      | equal t₁ t₂ => equal (t₁.relabel (Fin.castLE h)) (t₂.relabel (Fin.castLE h))
      | rel R ts => rel R fun r ↦ (ts r).relabel (Fin.castLE h)
      | imp φ₁ φ₂ => (φ₁.castLE h).imp (φ₂.castLE h)
      | all i θ => all (Fin.castLE h i) (θ.castLE h)
      | iSup φs => iSup fun idx ↦ (φs idx).castLE h
      | iInf φs => iInf fun idx ↦ (φs idx).castLE h := by
  cases φ <;> rfl

@[simp, grind =] theorem castLE_falsum (h : m ≤ n) :
    (falsum : FinVarInfFormula L ι m).castLE h = falsum := rfl

@[simp, grind =] theorem castLE_bot (h : m ≤ n) :
    (⊥ : FinVarInfFormula L ι m).castLE h = ⊥ := rfl

@[simp, grind =] theorem castLE_equal (h : m ≤ n) (t₁ t₂ : L.Term (Fin m)) :
    (equal t₁ t₂ : FinVarInfFormula L ι m).castLE h =
      equal (t₁.relabel (Fin.castLE h)) (t₂.relabel (Fin.castLE h)) := rfl

@[simp, grind =] theorem castLE_rel (h : m ≤ n) {l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.Term (Fin m)) :
    (rel R ts : FinVarInfFormula L ι m).castLE h =
      rel R fun r ↦ (ts r).relabel (Fin.castLE h) := rfl

@[simp, grind =] theorem castLE_imp (h : m ≤ n) (φ ψ : FinVarInfFormula L ι m) :
    (φ.imp ψ).castLE h = (φ.castLE h).imp (ψ.castLE h) := rfl

@[simp, grind =] theorem castLE_all (h : m ≤ n) (i : Fin m) (φ : FinVarInfFormula L ι m) :
    (all i φ).castLE h = all (Fin.castLE h i) (φ.castLE h) := rfl

@[simp, grind =] theorem castLE_iSup (h : m ≤ n) (φs : ι → FinVarInfFormula L ι m) :
    (iSup φs).castLE h = iSup fun idx ↦ (φs idx).castLE h := rfl

@[simp, grind =] theorem castLE_iInf (h : m ≤ n) (φs : ι → FinVarInfFormula L ι m) :
    (iInf φs).castLE h = iInf fun idx ↦ (φs idx).castLE h := rfl

@[simp, grind =] theorem castLE_not (h : m ≤ n) (φ : FinVarInfFormula L ι m) :
    φ.not.castLE h = (φ.castLE h).not := rfl

@[simp, grind =] theorem castLE_top (h : m ≤ n) :
    (⊤ : FinVarInfFormula L ι m).castLE h = ⊤ := rfl

@[simp, grind =] theorem castLE_inf (h : m ≤ n) (φ ψ : FinVarInfFormula L ι m) :
    (φ ⊓ ψ).castLE h = φ.castLE h ⊓ ψ.castLE h := rfl

@[simp, grind =] theorem castLE_sup (h : m ≤ n) (φ ψ : FinVarInfFormula L ι m) :
    (φ ⊔ ψ).castLE h = φ.castLE h ⊔ ψ.castLE h := rfl

@[simp, grind =] theorem castLE_iff (h : m ≤ n) (φ ψ : FinVarInfFormula L ι m) :
    (φ.iff ψ).castLE h = (φ.castLE h).iff (ψ.castLE h) := rfl

@[simp, grind =] theorem castLE_ex (h : m ≤ n) (i : Fin m) (φ : FinVarInfFormula L ι m) :
    (φ.ex i).castLE h = (φ.castLE h).ex (Fin.castLE h i) := rfl

/-- `castLE` maps `freeVarSet` by the image under `Fin.castLE h`. -/
@[simp, grind =] theorem freeVarSet_castLE (h : m ≤ n) (φ : FinVarInfFormula L ι m) :
    (φ.castLE h).freeVarSet = Fin.castLE h '' φ.freeVarSet := by
  induction φ with
  | falsum => simp
  | equal _ _ => simp [Set.image_union]
  | rel _ _ => simp [Set.image_iUnion]
  | imp _ _ ihφ ihψ => simp [ihφ, ihψ, Set.image_union]
  | all i _ ih =>
    simp only [castLE_all, freeVarSet_all, ih]
    rw [← Set.image_singleton (f := Fin.castLE h), ← Set.image_sdiff (Fin.castLE_injective h)]
  | iSup _ ih => simp [ih, Set.image_iUnion]
  | iInf _ ih => simp [ih, Set.image_iUnion]

/-- `castLE` preserves emptiness of `freeVarSet`. -/
theorem freeVarSet_castLE_eq_empty (h : m ≤ n) {φ : FinVarInfFormula L ι m}
    (hφ : φ.freeVarSet = ∅) : (φ.castLE h).freeVarSet = ∅ := by
  simp [hφ]

/-- Realization of `φ.castLE h` under `v : Fin n → M` agrees with `φ` under `v ∘ Fin.castLE h`. -/
@[simp, grind =] theorem realize_castLE {M : Type w} [L.Structure M] (h : m ≤ n)
    (φ : FinVarInfFormula L ι m) (v : Fin n → M) :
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
  | iSup _ ih => simp [ih]
  | iInf _ ih => simp [ih]

/-- Canonical embedding of finitary `FinVarFormula L k` into infinitary `FinVarInfFormula L ι k`. -/
@[expose]
def ofFinVarFormula : FinVarFormula L k → FinVarInfFormula L ι k
  | .falsum => .falsum
  | .equal t₁ t₂ => .equal t₁ t₂
  | .rel R ts => .rel R ts
  | .imp φ ψ => (ofFinVarFormula φ).imp (ofFinVarFormula ψ)
  | .all i φ => .all i (ofFinVarFormula φ)

/-- Recursive characterization of `FinVarInfFormula.ofFinVarFormula`. -/
theorem ofFinVarFormula_def (φ : FinVarFormula L k) :
    (ofFinVarFormula φ : FinVarInfFormula L ι k) = match φ with
      | .falsum => .falsum | .equal t₁ t₂ => .equal t₁ t₂ | .rel R ts => .rel R ts
      | .imp φ₁ φ₂ => (ofFinVarFormula φ₁).imp (ofFinVarFormula φ₂)
      | .all i θ => .all i (ofFinVarFormula θ) := by
  cases φ <;> rfl

@[simp, grind =] theorem ofFinVarFormula_falsum :
    (ofFinVarFormula (.falsum : FinVarFormula L k) : FinVarInfFormula L ι k) = .falsum := rfl

@[simp, grind =] theorem ofFinVarFormula_bot :
    (ofFinVarFormula (⊥ : FinVarFormula L k) : FinVarInfFormula L ι k) = ⊥ := rfl

@[simp, grind =] theorem ofFinVarFormula_equal (t₁ t₂ : L.Term (Fin k)) :
    (ofFinVarFormula (.equal t₁ t₂ : FinVarFormula L k) : FinVarInfFormula L ι k) =
      .equal t₁ t₂ := rfl

@[simp, grind =] theorem ofFinVarFormula_rel {l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.Term (Fin k)) :
    (ofFinVarFormula (.rel R ts : FinVarFormula L k) : FinVarInfFormula L ι k) = .rel R ts := rfl

@[simp, grind =] theorem ofFinVarFormula_imp (φ ψ : FinVarFormula L k) :
    (ofFinVarFormula (φ.imp ψ) : FinVarInfFormula L ι k) =
      (ofFinVarFormula φ).imp (ofFinVarFormula ψ) := rfl

@[simp, grind =] theorem ofFinVarFormula_all (i : Fin k) (φ : FinVarFormula L k) :
    (ofFinVarFormula (.all i φ) : FinVarInfFormula L ι k) = .all i (ofFinVarFormula φ) := rfl

@[simp, grind =] theorem ofFinVarFormula_not (φ : FinVarFormula L k) :
    (ofFinVarFormula φ.not : FinVarInfFormula L ι k) = (ofFinVarFormula φ).not := rfl

@[simp, grind =] theorem ofFinVarFormula_top :
    (ofFinVarFormula (⊤ : FinVarFormula L k) : FinVarInfFormula L ι k) = ⊤ := rfl

@[simp, grind =] theorem ofFinVarFormula_inf (φ ψ : FinVarFormula L k) :
    (ofFinVarFormula (φ ⊓ ψ) : FinVarInfFormula L ι k) =
      ofFinVarFormula φ ⊓ ofFinVarFormula ψ := rfl

@[simp, grind =] theorem ofFinVarFormula_sup (φ ψ : FinVarFormula L k) :
    (ofFinVarFormula (φ ⊔ ψ) : FinVarInfFormula L ι k) =
      ofFinVarFormula φ ⊔ ofFinVarFormula ψ := rfl

@[simp, grind =] theorem ofFinVarFormula_iff (φ ψ : FinVarFormula L k) :
    (ofFinVarFormula (φ.iff ψ) : FinVarInfFormula L ι k) =
      (ofFinVarFormula φ).iff (ofFinVarFormula ψ) := rfl

@[simp, grind =] theorem ofFinVarFormula_ex (i : Fin k) (φ : FinVarFormula L k) :
    (ofFinVarFormula (φ.ex i) : FinVarInfFormula L ι k) = (ofFinVarFormula φ).ex i := rfl

/-- `ofFinVarFormula` commutes with `castLE`. -/
@[simp, grind =] theorem ofFinVarFormula_castLE (h : m ≤ n) (φ : FinVarFormula L m) :
    (ofFinVarFormula (φ.castLE h) : FinVarInfFormula L ι n) =
      (ofFinVarFormula φ).castLE h := by
  induction φ with
  | falsum => rfl
  | equal _ _ => rw [FinVarFormula.castLE_equal, ofFinVarFormula_equal, ofFinVarFormula_equal,
      castLE_equal]
  | rel _ _ => rw [FinVarFormula.castLE_rel, ofFinVarFormula_rel, ofFinVarFormula_rel, castLE_rel]
  | imp _ _ ihφ ihψ =>
    rw [FinVarFormula.castLE_imp, ofFinVarFormula_imp, ihφ, ihψ, ofFinVarFormula_imp, castLE_imp]
  | all _ _ ih =>
    rw [FinVarFormula.castLE_all, ofFinVarFormula_all, ih, ofFinVarFormula_all, castLE_all]

/-- The free-variable set of `ofFinVarFormula φ` equals `φ.freeVars`. -/
@[simp, grind =] theorem freeVarSet_ofFinVarFormula (φ : FinVarFormula L k) :
    (ofFinVarFormula φ : FinVarInfFormula L ι k).freeVarSet = (φ.freeVars : Set (Fin k)) := by
  induction φ with
  | falsum => simp
  | equal t₁ t₂ => simp [t₁.coe_varFinset, t₂.coe_varFinset]
  | rel R ts => simp [fun r ↦ (ts r).coe_varFinset]
  | imp _ _ ihφ ihψ =>
    rw [ofFinVarFormula_imp, freeVarSet_imp, ihφ, ihψ, FinVarFormula.freeVars_imp, Finset.coe_union]
  | all i _ ih =>
    rw [ofFinVarFormula_all, freeVarSet_all, ih, FinVarFormula.freeVars_all, Finset.coe_erase]

/-- `ofFinVarFormula` preserves realization. -/
@[simp, grind =] theorem realize_ofFinVarFormula {M : Type w} [L.Structure M]
    (φ : FinVarFormula L k) (v : Fin k → M) :
    (ofFinVarFormula φ : FinVarInfFormula L ι k).Realize v ↔ φ.Realize v := by
  induction φ generalizing v with
  | falsum | equal _ _ | rel _ _ => rfl
  | imp _ _ ihφ ihψ =>
    rw [ofFinVarFormula_imp, realize_imp, ihφ, ihψ, FinVarFormula.realize_imp]
  | all _ _ ih =>
    rw [ofFinVarFormula_all, realize_all, FinVarFormula.realize_all]
    exact forall_congr' fun _ ↦ ih _

end CastLEAndEmbed

end FinVarInfFormula

/-! ### Partial evaluation under pebble assignments -/

section PartialEval

variable {L : Language.{u, v}} {ι : Type o} {k : ℕ}

/-- Combine a `Fin l`-tuple of optional values into an optional tuple `Fin l → α`. -/
@[expose]
def finAllSome {α : Type w} : ∀ {l : ℕ}, (Fin l → Option α) → Option (Fin l → α)
  | 0, _ => some Fin.elim0
  | _ + 1, f =>
    match finAllSome (f ∘ Fin.castSucc), f (Fin.last _) with
    | some xs, some x => some (Fin.snoc xs x)
    | _, _ => none

/-- `finAllSome f = some ms` holds if and only if `f r = some (ms r)` for every `r`. -/
theorem finAllSome_eq_some_iff {α : Type w} :
    ∀ {l : ℕ} (f : Fin l → Option α) (ms : Fin l → α),
      finAllSome f = some ms ↔ ∀ r, f r = some (ms r)
  | 0, f, ms => by
    have hms : Fin.elim0 = ms := Subsingleton.elim _ _
    simp [finAllSome, hms]
  | l + 1, f, ms => by
    simp only [finAllSome]
    rcases hinit : finAllSome (f ∘ Fin.castSucc) with _ | xs <;>
      rcases hlast : f (Fin.last l) with _ | x
    · simp only [reduceCtorEq, false_iff, not_forall]
      refine ⟨Fin.last l, ?_⟩
      simp [hlast]
    · simp only [reduceCtorEq, false_iff]
      intro h
      have hs := (finAllSome_eq_some_iff (f ∘ Fin.castSucc) (ms ∘ Fin.castSucc)).mpr fun i ↦
        h i.castSucc
      rw [hinit] at hs
      cases hs
    · simp only [reduceCtorEq, false_iff, not_forall]
      refine ⟨Fin.last l, ?_⟩
      simp [hlast]
    · simp only [Option.some.injEq]
      constructor
      · rintro rfl r
        refine Fin.lastCases ?_ (fun i ↦ ?_) r
        · simp [hlast]
        · simpa using (finAllSome_eq_some_iff (f ∘ Fin.castSucc) xs).mp hinit i
      · intro h
        have hxs : xs = ms ∘ Fin.castSucc := by
          have hs := (finAllSome_eq_some_iff (f ∘ Fin.castSucc) (ms ∘ Fin.castSucc)).mpr fun i ↦
            h i.castSucc
          rw [hinit] at hs
          exact Option.some.inj hs
        have hx : x = ms (Fin.last l) := by
          have hl := h (Fin.last l)
          rw [hlast] at hl
          exact Option.some.inj hl
        subst hxs hx
        funext r
        exact Fin.lastCases (by simp) (fun i ↦ by simp) r

/-- Evaluate a term over `Fin k` under a partial assignment `a : Fin k → Option M`. -/
@[expose]
def Term.evalOption {M : Type w} [L.Structure M] (a : Fin k → Option M) :
    L.Term (Fin k) → Option M
  | .var i => a i
  | .func f ts => (finAllSome fun r ↦ Term.evalOption a (ts r)).map (Structure.funMap f)

@[simp, grind =] theorem Term.evalOption_var {M : Type w} [L.Structure M]
    (a : Fin k → Option M) (i : Fin k) : Term.evalOption a (.var i : L.Term (Fin k)) = a i := rfl

@[simp, grind =] theorem Term.evalOption_func {M : Type w} [L.Structure M]
    (a : Fin k → Option M) {l : ℕ} (f : L.Functions l) (ts : Fin l → L.Term (Fin k)) :
    Term.evalOption a (.func f ts) =
      (finAllSome fun r ↦ Term.evalOption a (ts r)).map (Structure.funMap f) := rfl

/-- On total assignments `some ∘ v`, `Term.evalOption` evaluates to `some (t.realize v)`. -/
@[simp] theorem Term.evalOption_some {M : Type w} [L.Structure M] (v : Fin k → M)
    (t : L.Term (Fin k)) : Term.evalOption (some ∘ v) t = some (t.realize v) := by
  induction t with
  | var _ => rfl
  | func f ts ih =>
    have hall : finAllSome (fun r ↦ Term.evalOption (some ∘ v) (ts r)) =
        some (fun r ↦ (ts r).realize v) :=
      (finAllSome_eq_some_iff _ _).mpr ih
    simp [hall]

namespace FinVarInfFormula

/-- Partial evaluation of a `FinVarInfFormula L ι k` under a partial pebble assignment
`a : Fin k → Option M`. -/
@[expose]
def RealizeAt {M : Type w} [L.Structure M] : FinVarInfFormula L ι k → (Fin k → Option M) → Prop
  | falsum, _ => False
  | equal t₁ t₂, a =>
      ∃ m₁ m₂ : M,
        Term.evalOption a t₁ = some m₁ ∧ Term.evalOption a t₂ = some m₂ ∧ m₁ = m₂
  | rel R ts, a =>
      ∃ ms : Fin _ → M, (∀ r, Term.evalOption a (ts r) = some (ms r)) ∧ Structure.RelMap R ms
  | imp φ ψ, a => φ.RealizeAt a → ψ.RealizeAt a
  | all i φ, a => ∀ x : M, φ.RealizeAt (Function.update a i (some x))
  | iSup φs, a => ∃ idx, (φs idx).RealizeAt a
  | iInf φs, a => ∀ idx, (φs idx).RealizeAt a

/-- Recursive characterization of `FinVarInfFormula.RealizeAt`. -/
theorem realizeAt_def {M : Type w} [L.Structure M] (φ : FinVarInfFormula L ι k)
    (a : Fin k → Option M) :
    φ.RealizeAt a = match φ with
      | falsum => False
      | equal t₁ t₂ =>
          ∃ m₁ m₂ : M,
            Term.evalOption a t₁ = some m₁ ∧ Term.evalOption a t₂ = some m₂ ∧ m₁ = m₂
      | rel R ts =>
          ∃ ms : Fin _ → M, (∀ r, Term.evalOption a (ts r) = some (ms r)) ∧ Structure.RelMap R ms
      | imp φ₁ φ₂ => φ₁.RealizeAt a → φ₂.RealizeAt a
      | all i θ => ∀ x : M, θ.RealizeAt (Function.update a i (some x))
      | iSup φs => ∃ idx, (φs idx).RealizeAt a
      | iInf φs => ∀ idx, (φs idx).RealizeAt a := by
  cases φ <;> rfl

section RealizeAtLemmas

variable {M : Type w} [L.Structure M] {a : Fin k → Option M}

@[simp, grind =] theorem realizeAt_falsum :
    (falsum : FinVarInfFormula L ι k).RealizeAt a ↔ False := Iff.rfl

@[simp, grind =] theorem realizeAt_bot :
    (⊥ : FinVarInfFormula L ι k).RealizeAt a ↔ False := Iff.rfl

@[simp, grind =] theorem realizeAt_equal (t₁ t₂ : L.Term (Fin k)) :
    (equal t₁ t₂ : FinVarInfFormula L ι k).RealizeAt a ↔
      ∃ m₁ m₂ : M,
        Term.evalOption a t₁ = some m₁ ∧ Term.evalOption a t₂ = some m₂ ∧ m₁ = m₂ := Iff.rfl

@[simp, grind =] theorem realizeAt_rel {l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.Term (Fin k)) :
    (rel R ts : FinVarInfFormula L ι k).RealizeAt a ↔
      ∃ ms : Fin l → M, (∀ r, Term.evalOption a (ts r) = some (ms r)) ∧ Structure.RelMap R ms :=
  Iff.rfl

@[simp, grind =] theorem realizeAt_imp (φ ψ : FinVarInfFormula L ι k) :
    (φ.imp ψ).RealizeAt a ↔ (φ.RealizeAt a → ψ.RealizeAt a) := Iff.rfl

@[simp, grind =] theorem realizeAt_all (i : Fin k) (φ : FinVarInfFormula L ι k) :
    (all i φ).RealizeAt a ↔ ∀ x : M, φ.RealizeAt (Function.update a i (some x)) := Iff.rfl

@[simp, grind =] theorem realizeAt_iSup (φs : ι → FinVarInfFormula L ι k) :
    (iSup φs).RealizeAt a ↔ ∃ idx, (φs idx).RealizeAt a := Iff.rfl

@[simp, grind =] theorem realizeAt_iInf (φs : ι → FinVarInfFormula L ι k) :
    (iInf φs).RealizeAt a ↔ ∀ idx, (φs idx).RealizeAt a := Iff.rfl

@[simp, grind =] theorem realizeAt_not (φ : FinVarInfFormula L ι k) :
    φ.not.RealizeAt a ↔ ¬ φ.RealizeAt a := Iff.rfl

@[simp, grind =] theorem realizeAt_top :
    (⊤ : FinVarInfFormula L ι k).RealizeAt a ↔ True := by
  simp [top_def]

@[simp, grind =] theorem realizeAt_inf (φ ψ : FinVarInfFormula L ι k) :
    (φ ⊓ ψ).RealizeAt a ↔ φ.RealizeAt a ∧ ψ.RealizeAt a := by
  simp [inf_def]

@[simp, grind =] theorem realizeAt_sup (φ ψ : FinVarInfFormula L ι k) :
    (φ ⊔ ψ).RealizeAt a ↔ φ.RealizeAt a ∨ ψ.RealizeAt a := by
  simp only [sup_def, realizeAt_imp, realizeAt_not]; tauto

@[simp, grind =] theorem realizeAt_iff (φ ψ : FinVarInfFormula L ι k) :
    (φ.iff ψ).RealizeAt a ↔ (φ.RealizeAt a ↔ ψ.RealizeAt a) := by
  simp [iff_def, _root_.iff_def]

@[simp, grind =] theorem realizeAt_ex (i : Fin k) (φ : FinVarInfFormula L ι k) :
    (φ.ex i).RealizeAt a ↔ ∃ x : M, φ.RealizeAt (Function.update a i (some x)) := by
  simp [ex_def]

/-- On total assignments `some ∘ v`, `RealizeAt` coincides with `Realize`. -/
@[simp] theorem realizeAt_some (φ : FinVarInfFormula L ι k) (v : Fin k → M) :
    φ.RealizeAt (some ∘ v) ↔ φ.Realize v := by
  induction φ generalizing v with
  | falsum => rfl
  | equal t₁ t₂ =>
    simp [eq_comm]
  | rel R ts =>
    simp only [realizeAt_rel, Term.evalOption_some, Option.some.injEq, realize_rel]
    constructor
    · rintro ⟨ms, hms, hrel⟩
      have heq : ms = fun r ↦ (ts r).realize v := funext fun r ↦ (hms r).symm
      rwa [← heq]
    · intro hrel
      exact ⟨_, fun _ ↦ rfl, hrel⟩
  | imp φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | all i φ ih =>
    simp only [realizeAt_all, realize_all]
    refine forall_congr' fun x ↦ ?_
    have hupd : Function.update (some ∘ v) i (some x) = some ∘ Function.update v i x := by
      funext j
      by_cases hj : j = i <;> simp [hj]
    rw [hupd, ih]
  | iSup _ ih => simp [ih]
  | iInf _ ih => simp [ih]

end RealizeAtLemmas

end FinVarInfFormula

end PartialEval

/-! ### Finite-variable infinitary sentences -/

/-- An infinitary `k`-variable sentence: a `FinVarInfFormula L ι k` with no free variables. -/
abbrev FinVarInfSentence (L : Language.{u, v}) (ι : Type o) (k : ℕ) : Type (max u v o) :=
  {φ : FinVarInfFormula L ι k // φ.freeVarSet = ∅}

namespace FinVarInfSentence

section Operations

variable {L : Language.{u, v}} {ι : Type o} {k : ℕ}

/-- Negation of a `FinVarInfSentence`. -/
@[expose]
protected def not (φ : FinVarInfSentence L ι k) : FinVarInfSentence L ι k :=
  ⟨φ.1.not, by simp [φ.2]⟩

/-- Implication of two `FinVarInfSentence`s. -/
@[expose]
protected def imp (φ ψ : FinVarInfSentence L ι k) : FinVarInfSentence L ι k :=
  ⟨φ.1.imp ψ.1, by simp [φ.2, ψ.2]⟩

/-- Biconditional of two `FinVarInfSentence`s. -/
@[expose]
protected def iff (φ ψ : FinVarInfSentence L ι k) : FinVarInfSentence L ι k :=
  ⟨φ.1.iff ψ.1, by simp [φ.2, ψ.2]⟩

instance : Bot (FinVarInfSentence L ι k) := ⟨⟨⊥, rfl⟩⟩

instance : Top (FinVarInfSentence L ι k) := ⟨⟨⊤, by simp⟩⟩

instance : Inhabited (FinVarInfSentence L ι k) := ⟨⊥⟩

instance : Min (FinVarInfSentence L ι k) := ⟨fun φ ψ ↦ ⟨φ.1 ⊓ ψ.1, by simp [φ.2, ψ.2]⟩⟩

instance : Max (FinVarInfSentence L ι k) := ⟨fun φ ψ ↦ ⟨φ.1 ⊔ ψ.1, by simp [φ.2, ψ.2]⟩⟩

/-- Infinitary disjunction of `FinVarInfSentence`s indexed by `ι`. -/
@[expose]
protected def iSup (φs : ι → FinVarInfSentence L ι k) : FinVarInfSentence L ι k :=
  ⟨.iSup fun idx ↦ (φs idx).1, by simp [(φs _).2]⟩

/-- Infinitary conjunction of `FinVarInfSentence`s indexed by `ι`. -/
@[expose]
protected def iInf (φs : ι → FinVarInfSentence L ι k) : FinVarInfSentence L ι k :=
  ⟨.iInf fun idx ↦ (φs idx).1, by simp [(φs _).2]⟩

/-- Relabel a term over `Fin k` to `Empty ⊕ Fin n` using a partial slot assignment. -/
@[expose]
def relabelFinVarTerm {n : ℕ} (g : Fin k → Option (Fin n)) :
    ∀ t : L.Term (Fin k), (∀ j ∈ t.varSet, (g j).isSome) → L.Term (Empty ⊕ Fin n)
  | .var j, hj => .var (Sum.inr (Option.get (g j) (hj j (Set.mem_singleton j))))
  | .func f ts, hts => .func f fun r ↦
      relabelFinVarTerm g (ts r) fun j hj ↦ hts j (Set.mem_iUnion.mpr ⟨r, hj⟩)

/-- Translate a `FinVarInfFormula` into `L.BoundedFormulaInf ι Empty n` given a covering partial
slot assignment `g : Fin k → Option (Fin n)`. -/
@[expose]
def toBoundedFormulaInfAux :
    ∀ (φ : FinVarInfFormula L ι k) {n : ℕ} (g : Fin k → Option (Fin n)),
      (∀ j ∈ φ.freeVarSet, (g j).isSome) → L.BoundedFormulaInf ι Empty n
  | .falsum, _, _, _ => .falsum
  | .equal t₁ t₂, _, g, hg =>
      .equal (relabelFinVarTerm g t₁ fun j hj ↦ hg j (Set.mem_union_left _ hj))
        (relabelFinVarTerm g t₂ fun j hj ↦ hg j (Set.mem_union_right _ hj))
  | .rel R ts, _, g, hg =>
      .rel R fun r ↦ relabelFinVarTerm g (ts r) fun j hj ↦ hg j (Set.mem_iUnion.mpr ⟨r, hj⟩)
  | .imp φ ψ, _, g, hg =>
      (toBoundedFormulaInfAux φ g fun j hj ↦ hg j (Set.mem_union_left _ hj)).imp
        (toBoundedFormulaInfAux ψ g fun j hj ↦ hg j (Set.mem_union_right _ hj))
  | .all i φ, n, g, hg =>
      let g' : Fin k → Option (Fin (n + 1)) :=
        fun j ↦ if j = i then some (Fin.last n) else (g j).map Fin.castSucc
      (toBoundedFormulaInfAux φ g' fun j hj ↦ by
        by_cases hji : j = i
        · simp [g', hji]
        · simp only [g', hji, ↓reduceIte, Option.isSome_map]
          exact hg j ⟨hj, hji⟩).all
  | .iSup φs, _, g, hg =>
      .iSup fun idx ↦ toBoundedFormulaInfAux (φs idx) g fun j hj ↦
        hg j (Set.mem_iUnion.mpr ⟨idx, hj⟩)
  | .iInf φs, _, g, hg =>
      .iInf fun idx ↦ toBoundedFormulaInfAux (φs idx) g fun j hj ↦
        hg j (Set.mem_iUnion.mpr ⟨idx, hj⟩)

/-- Standard translation of a `FinVarInfSentence L ι k` to an infinitary sentence
`L.SentenceInf ι`, avoiding any nonemptiness hypothesis. -/
@[expose]
def toSentenceInf (φ : FinVarInfSentence L ι k) : L.SentenceInf ι :=
  toBoundedFormulaInfAux φ.1 (fun _ : Fin k ↦ none) fun j hj ↦ by simp [φ.2] at hj

/-- Definitional unfolding of `FinVarInfSentence.toSentenceInf`. -/
theorem toSentenceInf_def (φ : FinVarInfSentence L ι k) :
    φ.toSentenceInf =
      toBoundedFormulaInfAux φ.1 (fun _ : Fin k ↦ none) fun j hj ↦ by simp [φ.2] at hj := rfl

@[simp] theorem toSentenceInf_bot : (⊥ : FinVarInfSentence L ι k).toSentenceInf = ⊥ := by
  rw [toSentenceInf_def, BoundedFormulaInf.bot_def]; rfl

@[simp] theorem toSentenceInf_not (φ : FinVarInfSentence L ι k) :
    φ.not.toSentenceInf = φ.toSentenceInf.not := rfl

@[simp] theorem toSentenceInf_top : (⊤ : FinVarInfSentence L ι k).toSentenceInf = ⊤ := by
  rw [BoundedFormulaInf.top_def]; rfl

@[simp] theorem toSentenceInf_imp (φ ψ : FinVarInfSentence L ι k) :
    (φ.imp ψ).toSentenceInf = φ.toSentenceInf.imp ψ.toSentenceInf := rfl

@[simp] theorem toSentenceInf_inf (φ ψ : FinVarInfSentence L ι k) :
    (φ ⊓ ψ).toSentenceInf = φ.toSentenceInf ⊓ ψ.toSentenceInf := by
  rw [BoundedFormulaInf.inf_def]; rfl

@[simp] theorem toSentenceInf_sup (φ ψ : FinVarInfSentence L ι k) :
    (φ ⊔ ψ).toSentenceInf = φ.toSentenceInf ⊔ ψ.toSentenceInf := by
  rw [BoundedFormulaInf.sup_def]; rfl

@[simp] theorem toSentenceInf_iff (φ ψ : FinVarInfSentence L ι k) :
    (φ.iff ψ).toSentenceInf = φ.toSentenceInf.iff ψ.toSentenceInf := by
  rw [BoundedFormulaInf.iff_def, BoundedFormulaInf.inf_def]; rfl

@[simp] theorem toSentenceInf_iSup (φs : ι → FinVarInfSentence L ι k) :
    (FinVarInfSentence.iSup φs).toSentenceInf = .iSup fun idx ↦ (φs idx).toSentenceInf := rfl

@[simp] theorem toSentenceInf_iInf (φs : ι → FinVarInfSentence L ι k) :
    (FinVarInfSentence.iInf φs).toSentenceInf = .iInf fun idx ↦ (φs idx).toSentenceInf := rfl

/-- Satisfaction of a `FinVarInfSentence L ι k` in an `L`-structure `M` (including empty
carriers). -/
@[expose]
def Realize (φ : FinVarInfSentence L ι k) (M : Type w) [L.Structure M] : Prop :=
  SentenceInf.Realize φ.toSentenceInf M

/-- Definitional unfolding of `FinVarInfSentence.Realize`. -/
theorem realize_def (φ : FinVarInfSentence L ι k) (M : Type w) [L.Structure M] :
    φ.Realize M ↔ SentenceInf.Realize φ.toSentenceInf M := Iff.rfl

@[simp] theorem realize_bot (M : Type w) [L.Structure M] :
    (⊥ : FinVarInfSentence L ι k).Realize M ↔ False := by
  simp [realize_def]

@[simp] theorem realize_top (M : Type w) [L.Structure M] :
    (⊤ : FinVarInfSentence L ι k).Realize M ↔ True := by
  simp [realize_def, SentenceInf.realize_def, FormulaInf.realize_def]

@[simp] theorem realize_not (φ : FinVarInfSentence L ι k) (M : Type w) [L.Structure M] :
    φ.not.Realize M ↔ ¬ φ.Realize M := by
  simp [realize_def]

@[simp] theorem realize_imp (φ ψ : FinVarInfSentence L ι k) (M : Type w) [L.Structure M] :
    (φ.imp ψ).Realize M ↔ (φ.Realize M → ψ.Realize M) := by
  simp [realize_def]

@[simp] theorem realize_inf (φ ψ : FinVarInfSentence L ι k) (M : Type w) [L.Structure M] :
    (φ ⊓ ψ).Realize M ↔ φ.Realize M ∧ ψ.Realize M := by
  simp [realize_def]

@[simp] theorem realize_sup (φ ψ : FinVarInfSentence L ι k) (M : Type w) [L.Structure M] :
    (φ ⊔ ψ).Realize M ↔ φ.Realize M ∨ ψ.Realize M := by
  simp [realize_def]

@[simp] theorem realize_iff (φ ψ : FinVarInfSentence L ι k) (M : Type w) [L.Structure M] :
    (φ.iff ψ).Realize M ↔ (φ.Realize M ↔ ψ.Realize M) := by
  simp [realize_def]

@[simp] theorem realize_iSup (φs : ι → FinVarInfSentence L ι k) (M : Type w) [L.Structure M] :
    (FinVarInfSentence.iSup φs).Realize M ↔ ∃ idx, (φs idx).Realize M := by
  simp [realize_def]

@[simp] theorem realize_iInf (φs : ι → FinVarInfSentence L ι k) (M : Type w) [L.Structure M] :
    (FinVarInfSentence.iInf φs).Realize M ↔ ∀ idx, (φs idx).Realize M := by
  simp [realize_def]

private lemma realize_relabelFinVarTerm {M : Type w} [L.Structure M] {n : ℕ}
    (g : Fin k → Option (Fin n)) (xs : Fin n → M) (v : Fin k → M)
    (t : L.Term (Fin k)) (ht : ∀ j ∈ t.varSet, (g j).isSome)
    (hmatch : ∀ j ∈ t.varSet, ∀ s, g j = some s → xs s = v j) :
    (relabelFinVarTerm g t ht).realize (Sum.elim Empty.elim xs) = t.realize v := by
  induction t with
  | var j =>
    have hj := ht j (Set.mem_singleton j)
    rcases hgj : g j with _ | s
    · simp [hgj] at hj
    · simp only [relabelFinVarTerm, Term.realize_var, Sum.elim_inr]
      have hget : Option.get (g j) hj = s := by simp [hgj]
      rw [hget]
      exact hmatch j (Set.mem_singleton j) s hgj
  | func f ts ih =>
    simp only [relabelFinVarTerm, Term.realize_func]
    congr 1
    funext r
    exact ih r _ fun j hj s hs ↦ hmatch j (Set.mem_iUnion.mpr ⟨r, hj⟩) s hs

private lemma realize_toBoundedFormulaInfAux {M : Type w} [L.Structure M]
    (φ : FinVarInfFormula L ι k) {n : ℕ} (g : Fin k → Option (Fin n))
    (hg : ∀ j ∈ φ.freeVarSet, (g j).isSome) (xs : Fin n → M) (v : Fin k → M)
    (hmatch : ∀ j ∈ φ.freeVarSet, ∀ s, g j = some s → xs s = v j) :
    (toBoundedFormulaInfAux φ g hg).Realize Empty.elim xs ↔ φ.Realize v := by
  induction φ generalizing n xs v with
  | falsum => rfl
  | equal t₁ t₂ =>
    simp only [toBoundedFormulaInfAux, BoundedFormulaInf.realize_equal,
      FinVarInfFormula.realize_equal]
    rw [realize_relabelFinVarTerm g xs v t₁ _
        (fun j hj s hs ↦ hmatch j (Set.mem_union_left _ hj) s hs),
      realize_relabelFinVarTerm g xs v t₂ _
        (fun j hj s hs ↦ hmatch j (Set.mem_union_right _ hj) s hs)]
  | rel R ts =>
    simp only [toBoundedFormulaInfAux, BoundedFormulaInf.realize_rel, FinVarInfFormula.realize_rel]
    have hts : (fun r ↦ (relabelFinVarTerm g (ts r) fun j hj ↦
          hg j (Set.mem_iUnion.mpr ⟨r, hj⟩)).realize (Sum.elim Empty.elim xs)) =
        fun r ↦ (ts r).realize v :=
      funext fun r ↦ realize_relabelFinVarTerm g xs v (ts r) _ fun j hj s hs ↦
        hmatch j (Set.mem_iUnion.mpr ⟨r, hj⟩) s hs
    rw [hts]
  | imp φ ψ ihφ ihψ =>
    simp only [toBoundedFormulaInfAux, BoundedFormulaInf.realize_imp, FinVarInfFormula.realize_imp]
    exact imp_congr
      (ihφ g _ xs v fun j hj s hs ↦ hmatch j (Set.mem_union_left _ hj) s hs)
      (ihψ g _ xs v fun j hj s hs ↦ hmatch j (Set.mem_union_right _ hj) s hs)
  | all i φ ih =>
    simp only [toBoundedFormulaInfAux, BoundedFormulaInf.realize_all, FinVarInfFormula.realize_all]
    refine forall_congr' fun x ↦
      ih _ _ (Fin.snoc xs x) (Function.update v i x) fun j hj s hs ↦ ?_
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte, Option.some.injEq] at hs
      subst hs
      simp
    · simp only [hji, ↓reduceIte, Option.map_eq_some_iff] at hs
      rcases hs with ⟨s₀, hs₀, rfl⟩
      simp [hji, hmatch j ⟨hj, hji⟩ s₀ hs₀]
  | iSup φs ih =>
    simp only [toBoundedFormulaInfAux, BoundedFormulaInf.realize_iSup,
      FinVarInfFormula.realize_iSup]
    exact exists_congr fun idx ↦ ih idx g _ xs v fun j hj s hs ↦
      hmatch j (Set.mem_iUnion.mpr ⟨idx, hj⟩) s hs
  | iInf φs ih =>
    simp only [toBoundedFormulaInfAux, BoundedFormulaInf.realize_iInf,
      FinVarInfFormula.realize_iInf]
    exact forall_congr' fun idx ↦ ih idx g _ xs v fun j hj s hs ↦
      hmatch j (Set.mem_iUnion.mpr ⟨idx, hj⟩) s hs

/-- For any valuation `v : Fin k → M`, infinitary sentence realization `φ.Realize M` agrees with
formula realization `φ.1.Realize v`. -/
theorem realize_iff_formula (φ : FinVarInfSentence L ι k) {M : Type w} [L.Structure M]
    (v : Fin k → M) : φ.Realize M ↔ φ.1.Realize v := by
  rw [realize_def, SentenceInf.realize_def, FormulaInf.realize_def, toSentenceInf_def]
  exact realize_toBoundedFormulaInfAux φ.1 (fun _ ↦ none) _ (default : Fin 0 → M) v fun j hj ↦ by
    simp [φ.2] at hj

private lemma evalOption_relabelFinVarTerm {M : Type w} [L.Structure M] {n : ℕ}
    (g : Fin k → Option (Fin n)) (xs : Fin n → M) (a : Fin k → Option M)
    (t : L.Term (Fin k)) (ht : ∀ j ∈ t.varSet, (g j).isSome)
    (hmatch : ∀ j ∈ t.varSet, ∃ s, g j = some s ∧ a j = some (xs s)) :
    Term.evalOption a t =
      some ((relabelFinVarTerm g t ht).realize (Sum.elim Empty.elim xs)) := by
  induction t with
  | var j =>
    obtain ⟨s, hgs, ha⟩ := hmatch j (Set.mem_singleton j)
    have hget : Option.get (g j) (ht j (Set.mem_singleton j)) = s := by simp [hgs]
    simp [relabelFinVarTerm, ha, hget]
  | func f ts ih =>
    have hall : finAllSome (fun r ↦ Term.evalOption a (ts r)) =
        some (fun r ↦ (relabelFinVarTerm g (ts r) fun j hj ↦
          ht j (Set.mem_iUnion.mpr ⟨r, hj⟩)).realize (Sum.elim Empty.elim xs)) :=
      (finAllSome_eq_some_iff _ _).mpr fun r ↦
        ih r _ fun j hj ↦ hmatch j (Set.mem_iUnion.mpr ⟨r, hj⟩)
    simp [relabelFinVarTerm, hall]

private lemma realizeAt_iff_realize_toBoundedFormulaInfAux {M : Type w} [L.Structure M]
    (φ : FinVarInfFormula L ι k) {n : ℕ} (g : Fin k → Option (Fin n))
    (hg : ∀ j ∈ φ.freeVarSet, (g j).isSome) (xs : Fin n → M) (a : Fin k → Option M)
    (hmatch : ∀ j ∈ φ.freeVarSet, ∃ s, g j = some s ∧ a j = some (xs s)) :
    φ.RealizeAt a ↔ (toBoundedFormulaInfAux φ g hg).Realize Empty.elim xs := by
  induction φ generalizing n xs a with
  | falsum => rfl
  | equal t₁ t₂ =>
    have h₁ := evalOption_relabelFinVarTerm g xs a t₁
      (fun j hj ↦ hg j (Set.mem_union_left _ hj))
      fun j hj ↦ hmatch j (Set.mem_union_left _ hj)
    have h₂ := evalOption_relabelFinVarTerm g xs a t₂
      (fun j hj ↦ hg j (Set.mem_union_right _ hj))
      fun j hj ↦ hmatch j (Set.mem_union_right _ hj)
    simp [toBoundedFormulaInfAux, h₁, h₂, eq_comm]
  | rel R ts =>
    have hts : ∀ r, Term.evalOption a (ts r) = some ((relabelFinVarTerm g (ts r) fun j hj ↦
        hg j (Set.mem_iUnion.mpr ⟨r, hj⟩)).realize (Sum.elim Empty.elim xs)) := fun r ↦
      evalOption_relabelFinVarTerm g xs a (ts r) _ fun j hj ↦
        hmatch j (Set.mem_iUnion.mpr ⟨r, hj⟩)
    simp only [FinVarInfFormula.realizeAt_rel, toBoundedFormulaInfAux,
      BoundedFormulaInf.realize_rel]
    constructor
    · rintro ⟨ms, hms, hR⟩
      have heq : ms = fun r ↦ (relabelFinVarTerm g (ts r) _).realize (Sum.elim Empty.elim xs) :=
        funext fun r ↦ Option.some.inj ((hms r).symm.trans (hts r))
      rwa [← heq]
    · intro hR
      exact ⟨_, hts, hR⟩
  | imp φ ψ ihφ ihψ =>
    simp only [FinVarInfFormula.realizeAt_imp, toBoundedFormulaInfAux,
      BoundedFormulaInf.realize_imp]
    exact imp_congr
      (ihφ g _ xs a fun j hj ↦ hmatch j (Set.mem_union_left _ hj))
      (ihψ g _ xs a fun j hj ↦ hmatch j (Set.mem_union_right _ hj))
  | all i φ ih =>
    simp only [FinVarInfFormula.realizeAt_all, toBoundedFormulaInfAux,
      BoundedFormulaInf.realize_all]
    refine forall_congr' fun x ↦
      ih _ _ (Fin.snoc xs x) (Function.update a i (some x)) fun j hj ↦ ?_
    by_cases hji : j = i
    · subst hji
      exact ⟨Fin.last n, by simp, by simp⟩
    · obtain ⟨s, hgs, ha⟩ := hmatch j ⟨hj, hji⟩
      exact ⟨s.castSucc, by simp [hji, hgs], by simp [hji, ha]⟩
  | iSup φs ih =>
    simp only [FinVarInfFormula.realizeAt_iSup, toBoundedFormulaInfAux,
      BoundedFormulaInf.realize_iSup]
    exact exists_congr fun idx ↦
      ih idx g _ xs a fun j hj ↦ hmatch j (Set.mem_iUnion.mpr ⟨idx, hj⟩)
  | iInf φs ih =>
    simp only [FinVarInfFormula.realizeAt_iInf, toBoundedFormulaInfAux,
      BoundedFormulaInf.realize_iInf]
    exact forall_congr' fun idx ↦
      ih idx g _ xs a fun j hj ↦ hmatch j (Set.mem_iUnion.mpr ⟨idx, hj⟩)

/-- In every structure (including empty structures), sentence satisfaction `φ.Realize M`
coincides with partial evaluation at the empty pebble assignment `fun _ ↦ none`. -/
theorem realize_iff_realizeAt_none (φ : FinVarInfSentence L ι k) (M : Type w) [L.Structure M] :
    φ.Realize M ↔ φ.1.RealizeAt (M := M) (fun _ ↦ none) := by
  rw [realize_def, SentenceInf.realize_def, FormulaInf.realize_def, toSentenceInf_def]
  exact (realizeAt_iff_realize_toBoundedFormulaInfAux (M := M) φ.1 (fun _ ↦ none) _
    (default : Fin 0 → M) (fun _ ↦ none) fun j hj ↦ by simp [φ.2] at hj).symm

/-- Embed a `FinVarInfSentence L ι m` into `FinVarInfSentence L ι n` along `h : m ≤ n`. -/
@[expose]
def castLE {m n : ℕ} (h : m ≤ n) (φ : FinVarInfSentence L ι m) : FinVarInfSentence L ι n :=
  ⟨φ.1.castLE h, FinVarInfFormula.freeVarSet_castLE_eq_empty h φ.2⟩

/-- Definitional unfolding of `FinVarInfSentence.castLE`. -/
theorem castLE_def {m n : ℕ} (h : m ≤ n) (φ : FinVarInfSentence L ι m) :
    (φ.castLE h).1 = φ.1.castLE h := rfl

@[simp] theorem coe_castLE {m n : ℕ} (h : m ≤ n) (φ : FinVarInfSentence L ι m) :
    ((φ.castLE h : FinVarInfSentence L ι n) : FinVarInfFormula L ι n) = φ.1.castLE h := rfl

private lemma closed_inf_term_contradiction {M : Type w} [L.Structure M] [IsEmpty M]
    {m : ℕ} (t : L.Term (Fin m)) (ht : t.varSet = ∅) : False := by
  let t₀ : L.Term (Empty ⊕ Fin 0) :=
    relabelFinVarTerm (fun _ : Fin m ↦ (none : Option (Fin 0))) t fun j hj ↦ by simp [ht] at hj
  exact isEmptyElim (Term.realize (M := M) (Sum.elim Empty.elim (default : Fin 0 → M)) t₀)

private lemma castLE_realize_isEmpty {m n : ℕ} (h : m ≤ n) {M : Type w} [L.Structure M]
    [IsEmpty M] (ψ : FinVarInfFormula L ι m) (hψ : ψ.freeVarSet = ∅) :
    Realize ⟨ψ.castLE h, FinVarInfFormula.freeVarSet_castLE_eq_empty h hψ⟩ M ↔
      Realize ⟨ψ, hψ⟩ M := by
  induction ψ with
  | falsum =>
    change (⊥ : FinVarInfSentence L ι n).Realize M ↔ (⊥ : FinVarInfSentence L ι m).Realize M
    simp
  | equal t₁ _ =>
    simp only [FinVarInfFormula.freeVarSet_equal, Set.union_empty_iff] at hψ
    exact False.elim (closed_inf_term_contradiction (M := M) t₁ hψ.1)
  | rel R ts =>
    rename_i l
    cases l with
    | zero =>
      rw [realize_def, realize_def, SentenceInf.realize_def, SentenceInf.realize_def,
        FormulaInf.realize_def, FormulaInf.realize_def, toSentenceInf_def, toSentenceInf_def]
      dsimp only [FinVarInfFormula.castLE_rel, toBoundedFormulaInfAux]
      simp only [BoundedFormulaInf.realize_rel]
      exact iff_of_eq (congrArg (Structure.RelMap R) (funext fun r ↦ r.elim0))
    | succ l' =>
      have ht0 : (ts 0).varSet = ∅ := by
        simp only [FinVarInfFormula.freeVarSet_rel, Set.iUnion_eq_empty] at hψ
        exact hψ 0
      exact False.elim (closed_inf_term_contradiction (M := M) (ts 0) ht0)
  | imp ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [FinVarInfFormula.freeVarSet_imp, Set.union_empty_iff] at hψ
    have hL : (⟨(ψ₁.imp ψ₂).castLE h, FinVarInfFormula.freeVarSet_castLE_eq_empty h (by
        simp [hψ.1, hψ.2])⟩ : FinVarInfSentence L ι n) =
        FinVarInfSentence.imp ⟨ψ₁.castLE h, FinVarInfFormula.freeVarSet_castLE_eq_empty h hψ.1⟩
          ⟨ψ₂.castLE h, FinVarInfFormula.freeVarSet_castLE_eq_empty h hψ.2⟩ := rfl
    have hR : (⟨ψ₁.imp ψ₂, by simp [hψ.1, hψ.2]⟩ : FinVarInfSentence L ι m) =
        FinVarInfSentence.imp ⟨ψ₁, hψ.1⟩ ⟨ψ₂, hψ.2⟩ := rfl
    rw [hL, hR, realize_imp, realize_imp]
    exact imp_congr (ih₁ hψ.1) (ih₂ hψ.2)
  | all i θ =>
    rw [realize_def, realize_def, SentenceInf.realize_def, SentenceInf.realize_def,
      FormulaInf.realize_def, FormulaInf.realize_def, toSentenceInf_def, toSentenceInf_def]
    dsimp only [FinVarInfFormula.castLE_all, toBoundedFormulaInfAux]
    simp only [BoundedFormulaInf.realize_all]
    exact iff_of_true (fun x ↦ isEmptyElim x) (fun x ↦ isEmptyElim x)
  | iSup ψs ih =>
    simp only [FinVarInfFormula.freeVarSet_iSup, Set.iUnion_eq_empty] at hψ
    have hL : (⟨(FinVarInfFormula.iSup ψs).castLE h, FinVarInfFormula.freeVarSet_castLE_eq_empty h
        (by simp [hψ])⟩ : FinVarInfSentence L ι n) =
        FinVarInfSentence.iSup fun idx ↦
          ⟨(ψs idx).castLE h, FinVarInfFormula.freeVarSet_castLE_eq_empty h (hψ idx)⟩ := rfl
    have hR : (⟨FinVarInfFormula.iSup ψs, by simp [hψ]⟩ : FinVarInfSentence L ι m) =
        FinVarInfSentence.iSup fun idx ↦ ⟨ψs idx, hψ idx⟩ := rfl
    rw [hL, hR, realize_iSup, realize_iSup]
    exact exists_congr fun idx ↦ ih idx (hψ idx)
  | iInf ψs ih =>
    simp only [FinVarInfFormula.freeVarSet_iInf, Set.iUnion_eq_empty] at hψ
    have hL : (⟨(FinVarInfFormula.iInf ψs).castLE h, FinVarInfFormula.freeVarSet_castLE_eq_empty h
        (by simp [hψ])⟩ : FinVarInfSentence L ι n) =
        FinVarInfSentence.iInf fun idx ↦
          ⟨(ψs idx).castLE h, FinVarInfFormula.freeVarSet_castLE_eq_empty h (hψ idx)⟩ := rfl
    have hR : (⟨FinVarInfFormula.iInf ψs, by simp [hψ]⟩ : FinVarInfSentence L ι m) =
        FinVarInfSentence.iInf fun idx ↦ ⟨ψs idx, hψ idx⟩ := rfl
    rw [hL, hR, realize_iInf, realize_iInf]
    exact forall_congr' fun idx ↦ ih idx (hψ idx)

/-- Casting a `FinVarInfSentence` to a larger variable budget preserves satisfaction in every
structure (including empty structures). -/
@[simp] theorem realize_castLE {m n : ℕ} (h : m ≤ n) (φ : FinVarInfSentence L ι m)
    (M : Type w) [L.Structure M] : (φ.castLE h).Realize M ↔ φ.Realize M := by
  by_cases hM : Nonempty M
  · let v : Fin n → M := fun _ ↦ Classical.choice hM
    rw [realize_iff_formula (φ.castLE h) v, realize_iff_formula φ (v ∘ Fin.castLE h),
      castLE_def, FinVarInfFormula.realize_castLE]
  · have : IsEmpty M := not_nonempty_iff.mp hM
    exact castLE_realize_isEmpty h φ.1 φ.2

/-- Embed a finitary `FinVarSentence L k` into `FinVarInfSentence L ι k`. -/
@[expose]
def ofFinVarSentence (φ : FinVarSentence L k) : FinVarInfSentence L ι k :=
  ⟨FinVarInfFormula.ofFinVarFormula φ.1, by simp [φ.2]⟩

/-- Definitional unfolding of `FinVarInfSentence.ofFinVarSentence`. -/
theorem ofFinVarSentence_def (φ : FinVarSentence L k) :
    (ofFinVarSentence φ : FinVarInfSentence L ι k).1 = FinVarInfFormula.ofFinVarFormula φ.1 := rfl

@[simp] theorem coe_ofFinVarSentence (φ : FinVarSentence L k) :
    ((ofFinVarSentence φ : FinVarInfSentence L ι k) : FinVarInfFormula L ι k) =
      FinVarInfFormula.ofFinVarFormula φ.1 := rfl

private lemma ofFinVarSentence_realize_isEmpty {M : Type w} [L.Structure M] [IsEmpty M]
    (ψ : FinVarFormula L k) (hψ : ψ.freeVars = ∅) :
    Realize (ofFinVarSentence (ι := ι) ⟨ψ, hψ⟩) M ↔
      FinVarSentence.Realize ⟨ψ, hψ⟩ M := by
  induction ψ with
  | falsum =>
    change (⊥ : FinVarInfSentence L ι k).Realize M ↔ (⊥ : FinVarSentence L k).Realize M
    simp
  | equal t₁ _ =>
    simp only [FinVarFormula.freeVars_equal, Finset.union_eq_empty] at hψ
    exact False.elim (FinVarSentence.closed_term_contradiction (M := M) t₁ hψ.1)
  | rel R ts =>
    rename_i l
    cases l with
    | zero =>
      rw [realize_def, SentenceInf.realize_def, FormulaInf.realize_def, toSentenceInf_def,
        FinVarSentence.realize_def, Sentence.Realize, Formula.Realize,
        FinVarSentence.toSentence_def]
      dsimp only [ofFinVarSentence, FinVarInfFormula.ofFinVarFormula_rel, toBoundedFormulaInfAux,
        FinVarFormula.toFormula_rel, Relations.formula, Relations.boundedFormula,
        BoundedFormula.restrictFreeVar, BoundedFormula.Realize]
      simp only [BoundedFormulaInf.realize_rel]
      exact iff_of_eq (congrArg (Structure.RelMap R) (funext fun r ↦ r.elim0))
    | succ l' =>
      have ht0 : (ts 0).varFinset = ∅ := by
        simp only [FinVarFormula.freeVars_rel, Finset.eq_empty_iff_forall_notMem,
          Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists] at hψ
        exact Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hψ x 0 hx
      exact False.elim (FinVarSentence.closed_term_contradiction (M := M) (ts 0) ht0)
  | imp ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [FinVarFormula.freeVars_imp, Finset.union_eq_empty] at hψ
    have hL : ofFinVarSentence (ι := ι) ⟨ψ₁.imp ψ₂, by simp [hψ.1, hψ.2]⟩ =
        FinVarInfSentence.imp (ofFinVarSentence ⟨ψ₁, hψ.1⟩) (ofFinVarSentence ⟨ψ₂, hψ.2⟩) := rfl
    have hR : (⟨ψ₁.imp ψ₂, by simp [hψ.1, hψ.2]⟩ : FinVarSentence L k) =
        FinVarSentence.imp ⟨ψ₁, hψ.1⟩ ⟨ψ₂, hψ.2⟩ := rfl
    rw [hL, hR, realize_imp, FinVarSentence.realize_imp]
    exact imp_congr (ih₁ hψ.1) (ih₂ hψ.2)
  | all i θ =>
    rw [realize_def, SentenceInf.realize_def, FormulaInf.realize_def, toSentenceInf_def,
      FinVarSentence.realize_def, Sentence.Realize, Formula.Realize,
      FinVarSentence.toSentence_def]
    dsimp only [ofFinVarSentence, FinVarInfFormula.ofFinVarFormula_all, toBoundedFormulaInfAux,
      FinVarFormula.toFormula_all, BoundedFormula.restrictFreeVar]
    simp only [BoundedFormulaInf.realize_all, BoundedFormula.realize_all]
    exact iff_of_true (fun x ↦ isEmptyElim x) (fun x ↦ isEmptyElim x)

/-- Satisfaction of `ofFinVarSentence φ` coincides with satisfaction of `φ` in every structure
(including empty structures). -/
@[simp] theorem realize_ofFinVarSentence (φ : FinVarSentence L k) (M : Type w) [L.Structure M] :
    (ofFinVarSentence (ι := ι) φ).Realize M ↔ φ.Realize M := by
  by_cases hM : Nonempty M
  · let v : Fin k → M := fun _ ↦ Classical.choice hM
    rw [realize_iff_formula (ofFinVarSentence φ) v, FinVarSentence.realize_iff_formula φ v,
      ofFinVarSentence_def, FinVarInfFormula.realize_ofFinVarFormula]
  · have : IsEmpty M := not_nonempty_iff.mp hM
    exact ofFinVarSentence_realize_isEmpty φ.1 φ.2

end Operations

end FinVarInfSentence

/-! ### Isomorphism invariance and $L_{\infty\omega}^k$-equivalence -/

namespace StrongHomClass

variable {L : Language.{u, v}} {ι : Type o} {k : ℕ}
variable {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
variable {F : Type*} [EquivLike F M N] [StrongHomClass L F M N] (g : F)

/-- Isomorphisms preserve realization of `FinVarInfFormula`s under transported valuations. -/
@[simp] theorem realize_finVarInfFormula (φ : FinVarInfFormula L ι k) {v : Fin k → M} :
    φ.Realize (g ∘ v) ↔ φ.Realize v := by
  induction φ generalizing v with
  | falsum => rfl
  | equal t₁ t₂ =>
    simp only [FinVarInfFormula.realize_equal, HomClass.realize_term,
      EmbeddingLike.apply_eq_iff_eq g]
  | rel R ts =>
    simp only [FinVarInfFormula.realize_rel, HomClass.realize_term]
    exact _root_.FirstOrder.Language.StrongHomClass.map_rel g R _
  | imp φ ψ ihφ ihψ => simp only [FinVarInfFormula.realize_imp, ihφ, ihψ]
  | all i φ ih =>
    simp only [FinVarInfFormula.realize_all]
    refine (EquivLike.surjective g).forall.trans (forall_congr' fun x ↦ ?_)
    have hcomp : Function.update (g ∘ v) i (g x) = g ∘ Function.update v i x := by
      funext j
      by_cases hj : j = i <;> simp [hj]
    rw [hcomp, ih]
  | iSup φs ih => simp only [FinVarInfFormula.realize_iSup, ih]
  | iInf φs ih => simp only [FinVarInfFormula.realize_iInf, ih]

include g in
/-- Isomorphic structures satisfy the same infinitary `k`-variable sentences. -/
theorem realize_finVarInfSentence (φ : FinVarInfSentence L ι k) : φ.Realize M ↔ φ.Realize N := by
  rw [FinVarInfSentence.realize_def, FinVarInfSentence.realize_def]
  exact _root_.FirstOrder.Language.StrongHomClass.realize_sentenceInf g φ.toSentenceInf

end StrongHomClass

section InfEquivalence

variable {L : Language.{u, v}}

/-- Two `L`-structures `M` and `N` are `L_{∞ω}^k`-equivalent at branching carrier `ι` when they
satisfy the exact same `k`-variable infinitary sentences over `ι`. -/
@[expose]
def FinVarInfEquiv (L : Language.{u, v}) (ι : Type o) (k : ℕ) (M : Type w) (N : Type w')
    [L.Structure M] [L.Structure N] : Prop :=
  ∀ φ : FinVarInfSentence L ι k, φ.Realize M ↔ φ.Realize N

/-- Definitional unfolding of `FinVarInfEquiv`. -/
theorem finVarInfEquiv_def (ι : Type o) (k : ℕ) (M : Type w) (N : Type w')
    [L.Structure M] [L.Structure N] :
    FinVarInfEquiv L ι k M N = ∀ φ : FinVarInfSentence L ι k, φ.Realize M ↔ φ.Realize N := rfl

/-- Characterization of `FinVarInfEquiv` as pointwise agreement on `FinVarInfSentence L ι k`. -/
@[grind =] theorem finVarInfEquiv_iff {ι : Type o} {k : ℕ} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] :
    FinVarInfEquiv L ι k M N ↔ ∀ φ : FinVarInfSentence L ι k, φ.Realize M ↔ φ.Realize N := Iff.rfl

namespace FinVarInfEquiv

/-- `L_{∞ω}^k`-equivalence is reflexive. -/
@[refl] theorem refl (ι : Type o) (k : ℕ) (M : Type w) [L.Structure M] :
    FinVarInfEquiv L ι k M M :=
  fun _ ↦ Iff.rfl

section Operations

variable {ι : Type o} {M : Type w} {N : Type w'} {P : Type w''}
variable [L.Structure M] [L.Structure N] [L.Structure P]

/-- `L_{∞ω}^k`-equivalence is symmetric across universes. -/
@[symm] theorem symm {k : ℕ} (h : FinVarInfEquiv L ι k M N) : FinVarInfEquiv L ι k N M :=
  fun φ ↦ (h φ).symm

/-- `L_{∞ω}^k`-equivalence is transitive across universes. -/
@[trans] theorem trans {k : ℕ} (h₁ : FinVarInfEquiv L ι k M N) (h₂ : FinVarInfEquiv L ι k N P) :
    FinVarInfEquiv L ι k M P :=
  fun φ ↦ (h₁ φ).trans (h₂ φ)

/-- `L_{∞ω}^k`-equivalence is downward monotone in the variable budget `k`. -/
theorem mono {m n : ℕ} (h : m ≤ n) (hEquiv : FinVarInfEquiv L ι n M N) :
    FinVarInfEquiv L ι m M N :=
  fun φ ↦ by
    have hcast := hEquiv (φ.castLE h)
    rwa [FinVarInfSentence.realize_castLE, FinVarInfSentence.realize_castLE] at hcast

/-- `L_{∞ω}^k`-equivalence implies finitary `FO^k`-equivalence. -/
theorem finVarEquiv {k : ℕ} (hEquiv : FinVarInfEquiv L ι k M N) : FinVarEquiv L k M N :=
  fun φ ↦ by
    have hinf := hEquiv (FinVarInfSentence.ofFinVarSentence φ)
    rwa [FinVarInfSentence.realize_ofFinVarSentence,
      FinVarInfSentence.realize_ofFinVarSentence] at hinf

end Operations

end FinVarInfEquiv

/-- Isomorphic `L`-structures are `L_{∞ω}^k`-equivalent for every `ι` and `k`. -/
theorem Equiv.finVarInfEquiv {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (e : M ≃[L] N) (ι : Type o) (k : ℕ) : FinVarInfEquiv L ι k M N :=
  fun φ ↦ StrongHomClass.realize_finVarInfSentence e φ

end InfEquivalence

end PaperLib.FirstOrder.Language
