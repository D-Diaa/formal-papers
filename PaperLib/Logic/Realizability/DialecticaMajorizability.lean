module
public import PaperLib.Logic.ProofTheory.Rewriting
import Mathlib.Logic.Relation
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-!
# Gödel's System `T`, Dialectica Soundness, and Howard–Bezem Majorizability

Formalization of Gödel's finite-type calculus `T`, Tait–Newman strong normalization and
Church–Rosser confluence, Gödel's functional (Dialectica) interpretation for weakly extensional
Heyting and Peano arithmetic in all finite types with `Π^0_2` witness extraction, and
Howard–Bezem strong hereditary majorizability with uniform fan bounding, under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.Logic.Realizability.Dialectica.SystemTType`,
  `PaperLib.Logic.Realizability.Dialectica.GodelSystemTTerm`,
  `PaperLib.Logic.Realizability.Dialectica.SystemTStep`: intrinsically typed System `T` terms,
  standard set-theoretic evaluation, and one-step `βι`-reduction.
- `PaperLib.Logic.Realizability.Dialectica.TaitComputable`: Tait's reducibility-candidates
  predicate for strong normalization.
- `PaperLib.Logic.Realizability.Dialectica.HAOmegaFormula`,
  `PaperLib.Logic.Realizability.Dialectica.dialMatrix`,
  `PaperLib.Logic.Realizability.Dialectica.OmegaProvable`: syntax and Hilbert-style proof systems
  for `WE-HA^ω + AC + IP_∀ + MP^ω` and `WE-PA^ω`, together with the single-type Dialectica
  translation and Gödel–Gentzen negative translation `negTrans`.
- `PaperLib.Logic.Realizability.Dialectica.StrongMaj`,
  `PaperLib.Logic.Realizability.Dialectica.majorant`: Howard–Bezem strong hereditary
  majorizability and syntactic majorant translation.

## Main results

- `PaperLib.Logic.Realizability.Dialectica.systemT_taitComputability_strongNormalize`: Tait–Newman
  strong normalization, confluence, Church–Rosser, and unique normal forms for System `T`.
- `PaperLib.Logic.Realizability.Dialectica.dialecticaTranslation_haOmega_soundness`: soundness of
  Gödel's Dialectica interpretation for `WE-HA^ω + AC + IP_∀ + MP^ω`.
- `PaperLib.Logic.Realizability.Dialectica.dialectica_pi02_extraction`,
  `PaperLib.Logic.Realizability.Dialectica.paOmega_pi02_extraction`: `Π^0_2` witness extraction
  for `WE-HA^ω + AC + IP_∀ + MP^ω` and classical `WE-PA^ω`.
- `PaperLib.Logic.Realizability.Dialectica.howardBezem_hereditaryMajorizability_fan`: strong
  hereditary majorizability of closed System `T` terms and uniform fan bounding.

## References

- K. Gödel (1958), *Über eine bisher noch nicht benützte Erweiterung des finiten Standpunktes*,
  dialectica 12(3–4), 280–287.
- M. H. A. Newman (1942), *On Theories with a Combinatorial Definition of "Equivalence"*,
  Ann. of Math. 43(2), 223–243.
- W. W. Tait (1967), *Intensional interpretations of functionals of finite type I*,
  J. Symbolic Logic 32(2), 198–212.
- A. S. Troelstra (1973), *Metamathematical Investigation of Intuitionistic Arithmetic and
  Analysis*, Lecture Notes in Math. 344, Springer.
- M. Bezem (1985), *Strongly majorizable functionals of finite type: A model for barrecursion
  containing discontinuous functionals*, J. Symbolic Logic 50(3), 652–660.
- J. Avigad and S. Feferman (1998), *Gödel's Functional ("Dialectica") Interpretation*, in
  *Handbook of Proof Theory*, Studies in Logic 137, Elsevier, 337–405.
- U. Kohlenbach (2008), *Applied Proof Theory: Proof Interpretations and Their Use in
  Mathematics*, Springer Monographs in Mathematics.
-/
public section
namespace PaperLib.Logic.Realizability.Dialectica
/-! ## Section 1: Gödel's Finite-Type Calculus `T` -/
/-- Simple finite types over `ℕ` for Gödel's System `T`. -/ inductive SystemTType : Type where
  | nat : SystemTType | arrow : SystemTType → SystemTType → SystemTType
  deriving DecidableEq, Repr
/-- Standard set-theoretic interpretation of `σ : SystemTType`. -/ @[reducible, expose]
def SystemTType.eval : SystemTType → Type | .nat => ℕ | .arrow σ τ => σ.eval → τ.eval
/-- Canonical default element of `σ.eval`. -/ @[expose] def SystemTType.defaultVal :
    (σ : SystemTType) → σ.eval | .nat => 0 | .arrow _ τ => fun _ ↦ τ.defaultVal
/-- Intrinsically typed de Bruijn variable indices in context `Γ`. -/
inductive SystemTVar : List SystemTType → SystemTType → Type where
  | vz {σ Γ} : SystemTVar (σ :: Γ) σ | vs {σ τ Γ} : SystemTVar Γ τ → SystemTVar (σ :: Γ) τ
  deriving DecidableEq
/-- Context renaming mapping variables in `Γ` to variables of the same type in `Δ`. -/
@[ext] structure SystemTRen (Γ Δ : List SystemTType) : Type where
  /-- Underlying variable map. -/ apply : ∀ {σ : SystemTType}, SystemTVar Γ σ → SystemTVar Δ σ
instance {Γ Δ} : CoeFun (SystemTRen Γ Δ) fun _ ↦ ∀ {σ}, SystemTVar Γ σ → SystemTVar Δ σ := ⟨(·.1)⟩
/-- Intrinsically typed de Bruijn terms of Gödel's System `T`. -/
inductive GodelSystemTTerm : List SystemTType → SystemTType → Type where
  | var {Γ σ} : SystemTVar Γ σ → GodelSystemTTerm Γ σ | zero {Γ} : GodelSystemTTerm Γ .nat
  | succ {Γ} : GodelSystemTTerm Γ .nat → GodelSystemTTerm Γ .nat
  | recursor {Γ σ} : GodelSystemTTerm Γ σ → GodelSystemTTerm Γ (.arrow .nat (.arrow σ σ)) →
      GodelSystemTTerm Γ .nat → GodelSystemTTerm Γ σ
  | lam {Γ σ τ} : GodelSystemTTerm (σ :: Γ) τ → GodelSystemTTerm Γ (.arrow σ τ)
  | app {Γ σ τ} : GodelSystemTTerm Γ (.arrow σ τ) → GodelSystemTTerm Γ σ → GodelSystemTTerm Γ τ
/-- Simultaneous substitution mapping variables in `Γ` to terms in `Δ`. -/
@[ext] structure SystemTSubst (Γ Δ : List SystemTType) : Type where
  /-- Underlying term map. -/ apply : ∀ {σ : SystemTType}, SystemTVar Γ σ → GodelSystemTTerm Δ σ
instance {Γ Δ} : CoeFun (SystemTSubst Γ Δ) fun _ ↦ ∀ {σ}, SystemTVar Γ σ → GodelSystemTTerm Δ σ :=
  ⟨(·.1)⟩
/-- Semantic valuation environment for a typing context `Γ`. -/
@[ext] structure SystemTEnv (Γ : List SystemTType) : Type where
  /-- Underlying value map. -/ apply : ∀ {σ : SystemTType}, SystemTVar Γ σ → σ.eval
instance {Γ} : CoeFun (SystemTEnv Γ) fun _ ↦ ∀ {σ}, SystemTVar Γ σ → σ.eval := ⟨(·.1)⟩
private abbrev Ty := SystemTType
private abbrev Tm := GodelSystemTTerm
private abbrev Ren := SystemTRen
private abbrev Sub := SystemTSubst
private abbrev Env := SystemTEnv
private abbrev v0 {Γ σ} : Tm (σ :: Γ) σ := .var .vz
private abbrev v1 {Γ σ τ} : Tm (τ :: σ :: Γ) σ := .var (.vs .vz)
private abbrev v2 {Γ σ τ υ} : Tm (υ :: τ :: σ :: Γ) σ := .var (.vs (.vs .vz))
private abbrev v3 {Γ σ τ υ ω} : Tm (ω :: υ :: τ :: σ :: Γ) σ := .var (.vs (.vs (.vs .vz)))
private abbrev drop2 {Γ σ τ} : Sub Γ (τ :: σ :: Γ) := ⟨fun v ↦ .var (.vs (.vs v))⟩
private abbrev drop3 {Γ σ τ υ} : Sub Γ (υ :: τ :: σ :: Γ) := ⟨fun v ↦ .var (.vs (.vs (.vs v)))⟩
section
variable {Γ Δ Θ : List SystemTType} {σ τ α β : SystemTType}
/-- Identity renaming. -/ @[expose] def renId : SystemTRen Γ Γ := ⟨fun v ↦ v⟩
/-- Composition of renamings. -/ @[expose] def renComp (ρ₂ : SystemTRen Δ Θ)
    (ρ₁ : SystemTRen Γ Δ) : SystemTRen Γ Θ := ⟨fun v ↦ ρ₂ (ρ₁ v)⟩
/-- Weakening renaming. -/ @[expose] def renShift : SystemTRen Γ (σ :: Γ) := ⟨.vs⟩
/-- Lift a renaming under a binder. -/ @[expose] def renLift (ρ : SystemTRen Γ Δ) :
    SystemTRen (σ :: Γ) (σ :: Δ) := ⟨fun {_} v ↦ match v with | .vz => .vz | .vs v' => .vs (ρ v')⟩
/-- Apply a renaming to a System `T` term. -/ @[expose] def GodelSystemTTerm.rename :
    {Γ : List SystemTType} → {σ : SystemTType} → GodelSystemTTerm Γ σ → ∀ {Δ}, SystemTRen Γ Δ →
    GodelSystemTTerm Δ σ
  | _, _, .var v, _, ρ => .var (ρ v) | _, _, .zero, _, _ => .zero
  | _, _, .succ n, _, ρ => .succ (n.rename ρ) | _, _, .lam b, _, ρ => .lam (b.rename (renLift ρ))
  | _, _, .recursor z s n, _, ρ => .recursor (z.rename ρ) (s.rename ρ) (n.rename ρ)
  | _, _, .app f u, _, ρ => .app (f.rename ρ) (u.rename ρ)
/-- Weaken a term at index `0`. -/ @[expose] def GodelSystemTTerm.weaken
    (t : GodelSystemTTerm Γ σ) : GodelSystemTTerm (τ :: Γ) σ := t.rename renShift
/-- Identity substitution. -/ @[expose] def substId : SystemTSubst Γ Γ := ⟨.var⟩
/-- Prepend a term onto a substitution. -/ @[expose] def substCons (u : GodelSystemTTerm Δ σ)
    (θ : SystemTSubst Γ Δ) : SystemTSubst (σ :: Γ) Δ :=
  ⟨fun {_} v ↦ match v with | .vz => u | .vs v' => θ v'⟩
/-- Lift a substitution under a binder. -/ @[expose] def substLift (θ : SystemTSubst Γ Δ) :
    SystemTSubst (σ :: Γ) (σ :: Δ) :=
  ⟨fun {_} v ↦ match v with | .vz => .var .vz | .vs v' => (θ v').rename renShift⟩
/-- Apply a simultaneous substitution to a System `T` term. -/ @[expose]
def GodelSystemTTerm.subst : {Γ : List SystemTType} → {σ : SystemTType} →
    GodelSystemTTerm Γ σ → ∀ {Δ}, SystemTSubst Γ Δ → GodelSystemTTerm Δ σ
  | _, _, .var v, _, θ => θ v | _, _, .zero, _, _ => .zero
  | _, _, .succ n, _, θ => .succ (n.subst θ) | _, _, .lam b, _, θ => .lam (b.subst (substLift θ))
  | _, _, .recursor z s n, _, θ => .recursor (z.subst θ) (s.subst θ) (n.subst θ)
  | _, _, .app f u, _, θ => .app (f.subst θ) (u.subst θ)
/-- Single-variable substitution at index `0`. -/ @[expose] def GodelSystemTTerm.subst0
    (b : GodelSystemTTerm (σ :: Γ) τ) (u : GodelSystemTTerm Γ σ) : GodelSystemTTerm Γ τ :=
  b.subst (substCons u substId)
/-- Composition of substitutions. -/ @[expose] def substComp (η : SystemTSubst Δ Θ)
    (θ : SystemTSubst Γ Δ) : SystemTSubst Γ Θ := ⟨fun v ↦ (θ v).subst η⟩
/-- Convert a renaming into a substitution. -/ @[expose] def substOfRen (ρ : SystemTRen Γ Δ) :
    SystemTSubst Γ Δ := ⟨fun v ↦ .var (ρ v)⟩
private theorem substLift_of_ren (ρ : Ren Γ Δ) :
    substLift (σ := σ) (substOfRen ρ) = substOfRen (renLift ρ) := by ext _ v; cases v <;> rfl
private theorem substLift_id : substLift (σ := σ) (substId (Γ := Γ)) = substId := by
  ext _ v; cases v <;> rfl
private theorem subst_of_ren (ρ : Ren Γ Δ) (t : Tm Γ σ) : t.subst (substOfRen ρ) = t.rename ρ := by
  induction t generalizing Δ with
  | var => rfl | _ => simp_all [GodelSystemTTerm.subst, GodelSystemTTerm.rename, substLift_of_ren]
@[simp] theorem GodelSystemTTerm.subst_id (t : GodelSystemTTerm Γ σ) : t.subst substId = t := by
  induction t with | var => rfl | _ => simp_all [GodelSystemTTerm.subst, substLift_id]
@[simp] theorem GodelSystemTTerm.rename_id (t : GodelSystemTTerm Γ σ) : t.rename renId = t := by
  rw [← subst_of_ren]; exact subst_id t
private theorem subst_rename (θ : Sub Δ Θ) (ρ : Ren Γ Δ) (t : Tm Γ σ) :
    (t.rename ρ).subst θ = t.subst ⟨fun v ↦ θ (ρ v)⟩ := by
  have _ : ∀ {α A B C} (s : Sub B C) (r : Ren A B), substLift (σ := α) ⟨fun v ↦ s (r v)⟩ =
      ⟨fun v ↦ substLift s (renLift r v)⟩ := fun _ _ ↦ by ext _ v; cases v <;> rfl
  induction t generalizing Δ Θ <;> simp_all [GodelSystemTTerm.subst, GodelSystemTTerm.rename]
private theorem rename_comp (ρ₂ : Ren Δ Θ) (ρ₁ : Ren Γ Δ) (t : Tm Γ σ) :
    (t.rename ρ₁).rename ρ₂ = t.rename (renComp ρ₂ ρ₁) := by
  rw [← subst_of_ren, subst_rename]; exact subst_of_ren (renComp ρ₂ ρ₁) t
private theorem rename_subst (ρ : Ren Δ Θ) (θ : Sub Γ Δ) (t : Tm Γ σ) :
    (t.subst θ).rename ρ = t.subst ⟨fun v ↦ (θ v).rename ρ⟩ := by
  have _ : ∀ {α A B C} (r : Ren B C) (s : Sub A B), substLift (σ := α) ⟨fun v ↦ (s v).rename r⟩ =
      ⟨fun v ↦ (substLift s v).rename (renLift r)⟩ := fun _ _ ↦ by
    ext _ v; cases v with
    | vz => rfl | vs _ => simp [substLift, rename_comp, renComp, renLift, renShift]
  induction t generalizing Δ Θ <;> simp_all [GodelSystemTTerm.subst, GodelSystemTTerm.rename]
private theorem substLift_substComp (η : Sub Δ Θ) (θ : Sub Γ Δ) :
    substLift (σ := σ) (substComp η θ) = substComp (substLift η) (substLift θ) := by
  ext _ v; cases v with
  | vz => rfl | vs _ => simp only [substLift, substComp, rename_subst, subst_rename]; congr 1
private theorem subst_comp (η : Sub Δ Θ) (θ : Sub Γ Δ) (t : Tm Γ σ) :
    (t.subst θ).subst η = t.subst (substComp η θ) := by
  induction t generalizing Δ Θ with
  | var => rfl | _ => simp_all [GodelSystemTTerm.subst, substLift_substComp]
private theorem rename_subst0 (ρ : Ren Γ Δ) (b : Tm (σ :: Γ) τ) (u : Tm Γ σ) :
    (b.subst0 u).rename ρ = (b.rename (renLift ρ)).subst0 (u.rename ρ) := by
  simp only [GodelSystemTTerm.subst0, rename_subst, subst_rename]; congr 1; ext _ v; cases v <;> rfl
private theorem subst_subst0 (θ : Sub Γ Δ) (b : Tm (σ :: Γ) τ) (u : Tm Γ σ) :
    (b.subst0 u).subst θ = (b.subst (substLift θ)).subst0 (u.subst θ) := by
  simp only [GodelSystemTTerm.subst0, subst_comp]; congr 1; ext _ v; cases v with
  | vz => rfl | vs v => simp only [substComp, substCons, substId, substLift, subst_rename]
                        change θ v = (θ v).subst substId; simp
/-- Empty valuation environment. -/ @[expose] def emptyTEnv : SystemTEnv [] := ⟨fun v ↦ nomatch v⟩
/-- Extend a valuation environment at index `0`. -/ @[expose] def envCons (x : σ.eval)
    (ρ : SystemTEnv Γ) : SystemTEnv (σ :: Γ) :=
  ⟨fun {_} v ↦ match v with | .vz => x | .vs v' => ρ v'⟩
private abbrev eC := @envCons
@[simp] private theorem envCons_vz (x : σ.eval) (ρ : Env Γ) : envCons x ρ .vz = x := rfl
@[simp] private theorem envCons_vs (x : σ.eval) (ρ : Env Γ) (v : SystemTVar Γ τ) :
    envCons x ρ (.vs v) = ρ v := rfl
/-- Standard set-theoretic denotation of a System `T` term in environment `ρ`. -/ @[expose, simp]
def GodelSystemTTerm.eval :
    {Γ : List SystemTType} → {σ : SystemTType} → GodelSystemTTerm Γ σ → SystemTEnv Γ → σ.eval
  | _, _, .var v, ρ => ρ v | _, _, .zero, _ => 0 | _, _, .succ n, ρ => n.eval ρ + 1
  | _, _, .recursor z s n, ρ => Nat.rec (z.eval ρ) (fun k acc ↦ s.eval ρ k acc) (n.eval ρ)
  | _, _, .lam b, ρ => fun x ↦ b.eval (envCons x ρ) | _, _, .app f u, ρ => f.eval ρ (u.eval ρ)
private theorem eval_rename (r : Ren Γ Δ) (t : Tm Γ σ) (ρ : Env Δ) :
    (t.rename r).eval ρ = t.eval ⟨fun v ↦ ρ (r v)⟩ := by
  induction t generalizing Δ with
  | lam _ ih => funext x; simp only [GodelSystemTTerm.rename, GodelSystemTTerm.eval, ih]
                congr 1; ext _ v; cases v <;> rfl
  | _ => simp_all [GodelSystemTTerm.rename]
/-- Evaluate a simultaneous substitution termwise in `ρ`. -/ @[expose] def evalSubst
    (θ : SystemTSubst Γ Δ) (ρ : SystemTEnv Δ) : SystemTEnv Γ := ⟨fun v ↦ (θ v).eval ρ⟩
theorem GodelSystemTTerm.eval_subst (θ : SystemTSubst Γ Δ) (t : GodelSystemTTerm Γ σ)
    (ρ : SystemTEnv Δ) : (t.subst θ).eval ρ = t.eval (evalSubst θ ρ) := by
  induction t generalizing Δ with
  | lam _ ih => funext x; simp only [subst, eval, ih]; congr 1; ext _ v; cases v with
    | vz => rfl | vs _ => simp [evalSubst, substLift, eval_rename, renShift]
  | _ => simp_all [GodelSystemTTerm.subst, evalSubst]
theorem GodelSystemTTerm.eval_subst0 (b : GodelSystemTTerm (σ :: Γ) τ) (u : GodelSystemTTerm Γ σ)
    (ρ : SystemTEnv Γ) : (b.subst0 u).eval ρ = b.eval (envCons (u.eval ρ) ρ) := by
  simp only [subst0, eval_subst]; congr 1; ext _ v; cases v <;> rfl
@[simp] theorem eval_weaken (t : GodelSystemTTerm Γ σ) (x : τ.eval) (ρ : SystemTEnv Γ) :
    t.weaken.eval (envCons x ρ) = t.eval ρ := eval_rename renShift t (envCons x ρ)
end
/-- One-step `βι`-reduction on System `T` terms. -/
inductive SystemTStep : {Γ : List SystemTType} → {σ : SystemTType} →
    GodelSystemTTerm Γ σ → GodelSystemTTerm Γ σ → Prop where
  | beta {Γ σ τ} (b : GodelSystemTTerm (σ :: Γ) τ) (u) : SystemTStep (.app (.lam b) u) (b.subst0 u)
  | iotaZero {Γ σ} (z : GodelSystemTTerm Γ σ) (s) : SystemTStep (.recursor z s .zero) z
  | iotaSucc {Γ σ} (z : GodelSystemTTerm Γ σ) (s n) :
      SystemTStep (.recursor z s (.succ n)) (.app (.app s n) (.recursor z s n))
  | succCong {Γ n n'} : SystemTStep (Γ := Γ) n n' → SystemTStep (.succ n) (.succ n')
  | recZeroCong {Γ σ z z'} (s n) : SystemTStep (Γ := Γ) (σ := σ) z z' →
      SystemTStep (.recursor z s n) (.recursor z' s n)
  | recStepCong {Γ σ} (z : GodelSystemTTerm Γ σ) {s s'} (n) :
      SystemTStep s s' → SystemTStep (.recursor z s n) (.recursor z s' n)
  | recNatCong {Γ σ} (z : GodelSystemTTerm Γ σ) (s) {n n'} :
      SystemTStep n n' → SystemTStep (.recursor z s n) (.recursor z s n')
  | lamCong {Γ σ τ b b'} : SystemTStep (Γ := σ :: Γ) (σ := τ) b b' → SystemTStep (.lam b) (.lam b')
  | appLeftCong {Γ σ τ f f'} (u) : SystemTStep (Γ := Γ) (σ := .arrow σ τ) f f' →
      SystemTStep (.app f u) (.app f' u)
  | appRightCong {Γ σ τ} (f : GodelSystemTTerm Γ (.arrow σ τ)) {u u'} :
      SystemTStep u u' → SystemTStep (.app f u) (.app f u')
private abbrev Step := @SystemTStep
/-- Canonical default term at type `σ`. -/ @[expose] def defaultTerm {Γ} :
    (σ : SystemTType) → GodelSystemTTerm Γ σ | .nat => .zero | .arrow _ τ => .lam (defaultTerm τ)
section
variable {Γ Δ : List SystemTType} {σ τ : SystemTType}
theorem GodelSystemTTerm.eval_of_step {t t' : GodelSystemTTerm Γ σ} (h : SystemTStep t t')
    (ρ : SystemTEnv Γ) : t.eval ρ = t'.eval ρ := by
  induction h with
  | beta => simp [eval_subst0] | lamCong _ ih => funext x; simp [ih] | _ => simp [*]
private theorem step_subst (θ : Sub Γ Δ) {t t' : Tm Γ σ} (h : Step t t') :
    Step (t.subst θ) (t'.subst θ) := by
  induction h generalizing Δ with
  | beta => simp only [GodelSystemTTerm.subst, subst_subst0]; exact .beta _ _
  | iotaZero => exact .iotaZero _ _ | iotaSucc => exact .iotaSucc _ _ _
  | lamCong _ ih => exact .lamCong (ih (substLift θ)) | _ => constructor; solve_by_elim
private theorem step_rename (ρ : Ren Γ Δ) {t t' : Tm Γ σ} (h : Step t t') :
    Step (t.rename ρ) (t'.rename ρ) := by rw [← subst_of_ren, ← subst_of_ren]; exact step_subst _ h
/-- Numerals in `GodelSystemTTerm`. -/ @[expose] def numeral : ℕ → GodelSystemTTerm Γ .nat
  | 0 => .zero | n + 1 => .succ (numeral n)
@[simp] theorem eval_numeral (n : ℕ) (ρ : SystemTEnv Γ) : (numeral (Γ := Γ) n).eval ρ = n := by
  induction n <;> simp [numeral, *]
/-- System `T` addition. -/ def addTerm : GodelSystemTTerm Γ (.arrow .nat (.arrow .nat .nat)) :=
  .lam (.lam (.recursor v1 (.lam (.lam (.succ v0))) v0))
@[simp] theorem eval_addTerm (ρ : SystemTEnv Γ) (x y : ℕ) : addTerm.eval ρ x y = x + y := by
  simp only [addTerm, GodelSystemTTerm.eval, envCons]
  exact Nat.rec rfl (fun k ih ↦ by change Nat.rec x (fun _ a ↦ a + 1) k + 1 = _; rw [ih]; omega) y
/-- System `T` multiplication. -/ def mulTerm :
    GodelSystemTTerm Γ (.arrow .nat (.arrow .nat .nat)) :=
  .lam (.lam (.recursor .zero (.lam (.lam (.app (.app addTerm v0) v3))) v0))
@[simp] theorem eval_mulTerm (ρ : SystemTEnv Γ) (x y : ℕ) : mulTerm.eval ρ x y = x * y := by
  simp only [mulTerm, GodelSystemTTerm.eval, envCons, eval_addTerm]; induction y with
  | zero => rfl | succ k ih => change Nat.rec 0 (fun _ a ↦ a + x) k + x = _; rw [ih]; ring
/-- System `T` predecessor. -/ def predTerm : GodelSystemTTerm Γ (.arrow .nat .nat) :=
  .lam (.recursor .zero (.lam (.lam v1)) v0)
@[simp] theorem eval_predTerm (ρ : SystemTEnv Γ) (n : ℕ) : predTerm.eval ρ n = n - 1 := by
  cases n <;> rfl
/-- System `T` truncated subtraction. -/ def subTerm :
    GodelSystemTTerm Γ (.arrow .nat (.arrow .nat .nat)) :=
  .lam (.lam (.recursor v1 (.lam (.lam (.app predTerm v0))) v0))
@[simp] theorem eval_subTerm (ρ : SystemTEnv Γ) (x y : ℕ) : subTerm.eval ρ x y = x - y := by
  simp only [subTerm, GodelSystemTTerm.eval, envCons, eval_predTerm]; induction y with
  | zero => rfl | succ k ih => change Nat.rec x (fun _ a ↦ a - 1) k - 1 = _; rw [ih, Nat.sub_sub]
/-- System `T` conditional `if c = 0 then t else e`. -/ def ifZeroTerm :
    GodelSystemTTerm Γ (.arrow .nat (.arrow σ (.arrow σ σ))) :=
  .lam (.lam (.lam (.recursor v1 (.lam (.lam v2)) v2)))
@[simp] theorem eval_ifZeroTerm (ρ : SystemTEnv Γ) (c : ℕ) (t e : σ.eval) :
    (ifZeroTerm (σ := σ)).eval ρ c t e = if c = 0 then t else e := by cases c <;> rfl
/-- System `T` equality test `(x - y) + (y - x)`. -/ def eqBoolTerm :
    GodelSystemTTerm Γ (.arrow .nat (.arrow .nat .nat)) :=
  .lam (.lam (.app (.app addTerm (.app (.app subTerm v1) v0)) (.app (.app subTerm v0) v1)))
@[simp] theorem eval_eqBoolTerm (ρ : SystemTEnv Γ) (x y : ℕ) :
    eqBoolTerm.eval ρ x y = (x - y) + (y - x) := by simp [eqBoolTerm]
theorem eqBoolTerm_eq_zero_iff (ρ : SystemTEnv Γ) (x y : ℕ) :
    eqBoolTerm.eval ρ x y = 0 ↔ x = y := by
  simp only [eval_eqBoolTerm]; change (x - y) + (y - x) = 0 ↔ x = y; omega
/-- System `T` maximum `max x y`. -/ def maxNatTerm :
    GodelSystemTTerm Γ (.arrow .nat (.arrow .nat .nat)) :=
  .lam (.lam (.app (.app addTerm v1) (.app (.app subTerm v0) v1)))
@[simp] theorem eval_maxNatTerm (ρ : SystemTEnv Γ) (x y : ℕ) : maxNatTerm.eval ρ x y = max x y := by
  simp only [maxNatTerm, GodelSystemTTerm.eval, envCons_vz, envCons_vs, eval_addTerm, eval_subTerm]
  change x + (y - x) = max x y; omega
@[simp] theorem eval_defaultTerm (σ : SystemTType) (ρ : SystemTEnv Γ) :
    (defaultTerm (Γ := Γ) σ).eval ρ = σ.defaultVal := by
  induction σ generalizing Γ with
  | nat => rfl | arrow _ _ _ ih => funext _; simp [defaultTerm, SystemTType.defaultVal, ih]
/-- Append argument types of `σ` before `τ`. -/ @[reducible, expose] def addArgs :
    SystemTType → SystemTType → SystemTType
  | .nat, τ => τ | .arrow α σ', τ => .arrow α (addArgs σ' τ)
/-- Product type `σ × τ := ℕ → addArgs σ τ`. -/ @[reducible, expose] def prodType
    (σ τ : SystemTType) : SystemTType := .arrow .nat (addArgs σ τ)
private def closedLift (t : Tm [] σ) : Tm Γ σ := t.rename ⟨fun v ↦ nomatch v⟩
@[simp] private theorem eval_closedLift (t : Tm [] σ) (ρ : Env Γ) : (closedLift t).eval ρ =
    t.eval emptyTEnv := by rw [closedLift, eval_rename]; congr 1; ext _ v; exact nomatch v
private def lLT : (σ τ : Ty) → Tm [] (.arrow σ (addArgs σ τ))
  | .nat, .nat => .lam v0 | .nat, .arrow _ τ' => .lam (.lam (.app (closedLift (lLT .nat τ')) v1))
  | .arrow _ σ', τ => .lam (.lam (.app (closedLift (lLT σ' τ)) (.app v1 v0)))
private def pLT : (σ τ : Ty) → Tm [] (.arrow (addArgs σ τ) σ)
  | .nat, .nat => .lam v0
  | .nat, .arrow α τ' => .lam (.app (closedLift (pLT .nat τ')) (.app v0 (defaultTerm α)))
  | .arrow _ σ', τ => .lam (.lam (.app (closedLift (pLT σ' τ)) (.app v1 v0)))
private def lRT : (σ τ : Ty) → Tm [] (.arrow τ (addArgs σ τ))
  | .nat, _ => .lam v0 | .arrow _ σ', τ => .lam (.lam (.app (closedLift (lRT σ' τ)) v1))
private def pRT : (σ τ : Ty) → Tm [] (.arrow (addArgs σ τ) τ)
  | .nat, _ => .lam v0
  | .arrow α σ', τ => .lam (.app (closedLift (pRT σ' τ)) (.app v0 (defaultTerm α)))
private theorem pLT_lLT : ∀ (σ τ : Ty) (a : σ.eval),
    (pLT σ τ).eval emptyTEnv ((lLT σ τ).eval emptyTEnv a) = a
  | .nat, .nat, _ => by simp [pLT, lLT]
  | .nat, .arrow _ τ', a => by simpa [pLT, lLT] using pLT_lLT .nat τ' a
  | .arrow _ σ', τ, f => funext fun x ↦ by simpa [pLT, lLT] using pLT_lLT σ' τ (f x)
private theorem pRT_lRT : ∀ (σ τ : Ty) (b : τ.eval),
    (pRT σ τ).eval emptyTEnv ((lRT σ τ).eval emptyTEnv b) = b
  | .nat, _, _ => rfl | .arrow _ σ', τ, b => by simpa [pRT, lRT] using pRT_lRT σ' τ b
/-- Semantic pairing. -/ def pairVal (a : σ.eval) (b : τ.eval) : (prodType σ τ).eval :=
  fun c ↦ if c = 0 then (lLT σ τ).eval emptyTEnv a else (lRT σ τ).eval emptyTEnv b
/-- Semantic first projection. -/ def fstVal (p : (prodType σ τ).eval) : σ.eval :=
  (pLT σ τ).eval emptyTEnv (p 0)
/-- Semantic second projection. -/ def sndVal (p : (prodType σ τ).eval) : τ.eval :=
  (pRT σ τ).eval emptyTEnv (p 1)
@[simp] theorem fstVal_pairVal (a : σ.eval) (b : τ.eval) : fstVal (pairVal a b) = a := by
  simp [fstVal, pairVal, pLT_lLT]
@[simp] theorem sndVal_pairVal (a : σ.eval) (b : τ.eval) : sndVal (pairVal a b) = b := by
  simp [sndVal, pairVal, pRT_lRT]
/-- System `T` pairing combinator. -/ def pairTerm (a : GodelSystemTTerm Γ σ)
    (b : GodelSystemTTerm Γ τ) : GodelSystemTTerm Γ (prodType σ τ) :=
  .lam (.app (.app (.app ifZeroTerm v0) (.app (closedLift (lLT σ τ)) a.weaken))
    (.app (closedLift (lRT σ τ)) b.weaken))
/-- System `T` first projection. -/ def fstTerm (p : GodelSystemTTerm Γ (prodType σ τ)) :
    GodelSystemTTerm Γ σ := .app (closedLift (pLT σ τ)) (.app p .zero)
/-- System `T` second projection. -/ def sndTerm (p : GodelSystemTTerm Γ (prodType σ τ)) :
    GodelSystemTTerm Γ τ := .app (closedLift (pRT σ τ)) (.app p (.succ .zero))
@[simp] theorem eval_pairTerm (a : GodelSystemTTerm Γ σ) (b : GodelSystemTTerm Γ τ)
    (ρ : SystemTEnv Γ) : (pairTerm a b).eval ρ = pairVal (a.eval ρ) (b.eval ρ) := by
  funext c; simp [pairTerm, pairVal]
@[simp] theorem eval_fstTerm (p : GodelSystemTTerm Γ (prodType σ τ)) (ρ : SystemTEnv Γ) :
    (fstTerm p).eval ρ = fstVal (p.eval ρ) := by simp [fstTerm, fstVal]
@[simp] theorem eval_sndTerm (p : GodelSystemTTerm Γ (prodType σ τ)) (ρ : SystemTEnv Γ) :
    (sndTerm p).eval ρ = sndVal (p.eval ρ) := by simp [sndTerm, sndVal]
theorem eval_fst_pair (a : GodelSystemTTerm Γ σ) (b : GodelSystemTTerm Γ τ)
    (ρ : SystemTEnv Γ) : (fstTerm (pairTerm a b)).eval ρ = a.eval ρ := by simp
theorem eval_snd_pair (a : GodelSystemTTerm Γ σ) (b : GodelSystemTTerm Γ τ)
    (ρ : SystemTEnv Γ) : (sndTerm (pairTerm a b)).eval ρ = b.eval ρ := by simp
end
/-! ## Section 2: Tait's Strong Normalization and Church–Rosser Confluence -/
/-- Tait's reducibility-candidates logical predicate for strong normalization of System `T`. -/
def TaitComputable : {Γ : List SystemTType} → {σ : SystemTType} → GodelSystemTTerm Γ σ → Prop
  | _, .nat, t => Acc (fun b a ↦ SystemTStep a b) t
  | Γ, .arrow σ _, t => ∀ {Δ} (ρ : SystemTRen Γ Δ) (u : GodelSystemTTerm Δ σ),
      TaitComputable u → TaitComputable (.app (t.rename ρ) u)
/-- Neutral (non-abstraction) System `T` terms. -/
def IsNeutralTerm : {Γ : List SystemTType} → {σ : SystemTType} → GodelSystemTTerm Γ σ → Prop
  | _, _, .lam _ => False | _, _, _ => True
private abbrev TC := @TaitComputable
private abbrev Rtg := @Relation.ReflTransGen
private theorem step_app_cases {Γ α β} {f : Tm Γ (.arrow α β)} {u : Tm Γ α} {w : Tm Γ β}
    (h : Step (.app f u) w) : (∃ b, f = .lam b ∧ w = b.subst0 u) ∨
    (∃ f', Step f f' ∧ w = .app f' u) ∨ (∃ u', Step u u' ∧ w = .app f u') := by
  cases h with
  | beta b _ => exact .inl ⟨b, rfl, rfl⟩ | appLeftCong _ hf => exact .inr (.inl ⟨_, hf, rfl⟩)
  | appRightCong _ hu => exact .inr (.inr ⟨_, hu, rfl⟩)
private theorem step_rec_cases {Γ σ} {z : Tm Γ σ} {s : Tm Γ (.arrow .nat (.arrow σ σ))}
    {n : Tm Γ .nat} {w : Tm Γ σ} (h : Step (.recursor z s n) w) :
    (n = .zero ∧ w = z) ∨ (∃ k, n = .succ k ∧ w = .app (.app s k) (.recursor z s k)) ∨
    (∃ z', Step z z' ∧ w = .recursor z' s n) ∨ (∃ s', Step s s' ∧ w = .recursor z s' n) ∨
    (∃ n', Step n n' ∧ w = .recursor z s n') := by
  cases h with
  | iotaZero => exact .inl ⟨rfl, rfl⟩ | iotaSucc => exact .inr (.inl ⟨_, rfl, rfl⟩)
  | recZeroCong _ _ hz => exact .inr (.inr (.inl ⟨_, hz, rfl⟩))
  | recStepCong _ _ hs => exact .inr (.inr (.inr (.inl ⟨_, hs, rfl⟩)))
  | recNatCong _ _ hn => exact .inr (.inr (.inr (.inr ⟨_, hn, rfl⟩)))
private theorem step_rename_inv {Γ Δ} (ρ : Ren Γ Δ) :
    ∀ {σ} (t : Tm Γ σ) {s' : Tm Δ σ}, Step (t.rename ρ) s' → ∃ t', Step t t' ∧ s' = t'.rename ρ
  | _, .var _, _, h | _, .zero, _, h => by cases h
  | _, .succ n, _, h => by cases h with
    | succCong hn => obtain ⟨_, hn', rfl⟩ := step_rename_inv ρ n hn; exact ⟨_, .succCong hn', rfl⟩
  | _, .lam b, _, h => by cases h with
    | lamCong hb => obtain ⟨_, hb', rfl⟩ := step_rename_inv (renLift ρ) b hb
                    exact ⟨_, .lamCong hb', rfl⟩
  | _, .app f u, _, h => by
      rcases step_app_cases h with ⟨_, hf, rfl⟩ | ⟨_, hf, rfl⟩ | ⟨_, hu, rfl⟩
      · obtain ⟨b, rfl⟩ : ∃ b, f = .lam b := by cases f <;> simp_all [GodelSystemTTerm.rename]
        cases hf; exact ⟨b.subst0 u, .beta b u, (rename_subst0 ρ b u).symm⟩
      · obtain ⟨_, hf', rfl⟩ := step_rename_inv ρ f hf; exact ⟨_, .appLeftCong u hf', rfl⟩
      · obtain ⟨_, hu', rfl⟩ := step_rename_inv ρ u hu; exact ⟨_, .appRightCong f hu', rfl⟩
  | _, .recursor z s n, _, h => by
      rcases step_rec_cases h with
        ⟨hn, rfl⟩ | ⟨_, hn, rfl⟩ | ⟨_, hz, rfl⟩ | ⟨_, hs, rfl⟩ | ⟨_, hn, rfl⟩
      · rw [(by cases n <;> simp_all [GodelSystemTTerm.rename] : n = .zero)]
        exact ⟨z, .iotaZero z s, rfl⟩
      · obtain ⟨k, rfl⟩ : ∃ k, n = .succ k := by cases n <;> simp_all [GodelSystemTTerm.rename]
        cases hn; exact ⟨_, .iotaSucc z s k, rfl⟩
      · obtain ⟨_, hz', rfl⟩ := step_rename_inv ρ z hz; exact ⟨_, .recZeroCong s n hz', rfl⟩
      · obtain ⟨_, hs', rfl⟩ := step_rename_inv ρ s hs; exact ⟨_, .recStepCong z n hs', rfl⟩
      · obtain ⟨_, hn', rfl⟩ := step_rename_inv ρ n hn; exact ⟨_, .recNatCong z s hn', rfl⟩
section
variable {Γ Δ : List SystemTType} {σ τ α β : SystemTType}
@[simp] theorem taitComputable_nat_iff (t : GodelSystemTTerm Γ .nat) :
    TaitComputable t ↔ Acc (fun b a ↦ SystemTStep a b) t := Iff.rfl
theorem taitComputable_arrow_iff (t : GodelSystemTTerm Γ (.arrow σ τ)) :
    TaitComputable t ↔ ∀ {Δ} (ρ : SystemTRen Γ Δ) (u : GodelSystemTTerm Δ σ),
      TaitComputable u → TaitComputable (.app (t.rename ρ) u) := Iff.rfl
private theorem acc_rename (ρ : Ren Γ Δ) {t : Tm Γ σ} (ht : Acc (fun b a ↦ Step a b) t) :
    Acc (fun b a ↦ Step a b) (t.rename ρ) := by
  induction ht with | intro t _ ih =>
    exact ⟨_, fun _ hs' ↦ let ⟨t', htt', h⟩ := step_rename_inv ρ t hs'; h ▸ ih t' htt'⟩
/-- `TaitComputable` is invariant under context renaming. -/
theorem TaitComputable.rename (ρ : SystemTRen Γ Δ) {t : GodelSystemTTerm Γ σ}
    (ht : TaitComputable t) : TaitComputable (t.rename ρ) := by
  induction σ generalizing Γ Δ with
  | nat => exact acc_rename ρ ht
  | arrow _ _ _ _ => intro _ ρ' u hu; rw [rename_comp]; exact ht (renComp ρ' ρ) u hu
/-- `TaitComputable` is preserved under one-step `βι`-reduction (CR2). -/
theorem taitComputable_step {t t' : GodelSystemTTerm Γ σ}
    (ht : TaitComputable t) (hstep : SystemTStep t t') : TaitComputable t' := by
  induction σ generalizing Γ with
  | nat => exact Acc.inv ht hstep
  | arrow _ _ _ ihβ => intro _ ρ u hu; exact ihβ (ht ρ u hu) (.appLeftCong u (step_rename ρ hstep))
private theorem taitComputable_rtg {t t' : Tm Γ σ} (ht : TC t) (h : Rtg Step t t') : TC t' := by
  induction h with | refl => exact ht | tail _ hs ih => exact taitComputable_step ih hs
private theorem tait_cr1_cr3 (σ : Ty) :
    (∀ {Γ} (t : Tm Γ σ), TC t → Acc (fun b a ↦ Step a b) t) ∧
    (∀ {Γ} (t : Tm Γ σ), IsNeutralTerm t → (∀ t', Step t t' → TC t') → TC t) := by
  induction σ with
  | nat => exact ⟨fun _ ht ↦ ht, fun t _ hred ↦ ⟨t, fun t' hs ↦ hred t' hs⟩⟩
  | arrow α _ ihα ihβ =>
      refine ⟨fun {Γ} t ht ↦ ?_, fun {_} t ht hred Δ ρ u hu ↦ ?_⟩
      · have h0 := ihβ.1 _ (ht renShift v0 (ihα.2 v0 trivial fun _ h ↦ by cases h))
        clear ht; generalize hw : GodelSystemTTerm.app (t.rename renShift) v0 = w at h0
        induction h0 generalizing t with | intro _ _ ih =>
          exact ⟨t, fun t' hs ↦ ih _ (hw ▸ .appLeftCong v0 (step_rename renShift hs)) t' rfl⟩
      · have huacc := ihα.1 u hu; revert hu; induction huacc with | intro u _ ihu =>
          intro hu; refine ihβ.2 (.app (t.rename ρ) u) trivial fun w hw ↦ ?_
          rcases step_app_cases hw with ⟨_, hlam, _⟩ | ⟨_, hs', rfl⟩ | ⟨_, hu', rfl⟩
          · cases t with | lam _ => exact ht.elim | _ => simp [GodelSystemTTerm.rename] at hlam
          · obtain ⟨t', htt', rfl⟩ := step_rename_inv ρ t hs'; exact hred t' htt' ρ u hu
          · exact ihu _ hu' (taitComputable_step hu hu')
/-- CR1: Every Tait-computable term is strongly normalizing (`Acc`). -/
theorem taitComputable_acc {t : GodelSystemTTerm Γ σ} (ht : TaitComputable t) :
    Acc (fun b a ↦ SystemTStep a b) t := (tait_cr1_cr3 σ).1 t ht
/-- CR3: Neutral terms whose one-step reducts are computable are computable. -/
theorem taitComputable_of_neutral {t : GodelSystemTTerm Γ σ} (ht : IsNeutralTerm t)
    (hred : ∀ t', SystemTStep t t' → TaitComputable t') : TaitComputable t :=
  (tait_cr1_cr3 σ).2 t ht hred
private theorem rtg_subst_right (t : Tm Γ σ) {θ θ' : Sub Γ Δ}
    (h : ∀ {τ} (v : SystemTVar Γ τ), Rtg Step (θ v) (θ' v)) :
    Rtg Step (t.subst θ) (t.subst θ') := by
  induction t generalizing Δ with
  | var v => exact h v | zero => exact .refl
  | succ _ ih => exact (ih h).lift _ fun _ _ s ↦ SystemTStep.succCong s
  | recursor _ _ _ ihz ihs ihn =>
      exact ((ihz h).lift _ fun _ _ s ↦ SystemTStep.recZeroCong _ _ s).trans
        (((ihs h).lift _ fun _ _ s ↦ SystemTStep.recStepCong _ _ s).trans
          ((ihn h).lift _ fun _ _ s ↦ SystemTStep.recNatCong _ _ s))
  | lam _ ih =>
      refine (ih fun {_} v ↦ ?_).lift _ fun _ _ s ↦ SystemTStep.lamCong s
      cases v with
      | vz => exact .refl
      | vs v =>
          exact (h v).lift (fun t : Tm Δ _ ↦ t.rename renShift)
            (fun _ _ s ↦ step_rename renShift s)
  | app _ _ ihf ihu =>
      exact ((ihf h).lift _ fun _ _ s ↦ SystemTStep.appLeftCong _ s).trans
        ((ihu h).lift _ fun _ _ s ↦ SystemTStep.appRightCong _ s)
private theorem rtg_subst0_right (b : Tm (σ :: Γ) τ) {u u' : Tm Γ σ} (hu : Step u u') :
    Rtg Step (b.subst0 u) (b.subst0 u') :=
  rtg_subst_right b fun {_} v ↦ by cases v with | vz => exact .single hu | vs _ => exact .refl
private theorem tait_beta : ∀ (b : Tm (σ :: Γ) τ), Acc (fun y x ↦ Step x y) b →
    ∀ (u : Tm Γ σ), Acc (fun y x ↦ Step x y) u → TC u → TC (b.subst0 u) → TC (.app (.lam b) u) := by
  intro b hb; induction hb with | intro b _ ihb =>
    intro u huacc; induction huacc with | intro u hu_inv ihu =>
      intro hu hbu; refine taitComputable_of_neutral trivial fun w hw ↦ ?_
      cases hw with
      | beta => exact hbu
      | appLeftCong _ hf => cases hf with | lamCong hb' =>
          exact ihb _ hb' u ⟨u, hu_inv⟩ hu (taitComputable_rtg hbu (.single (step_subst _ hb')))
      | appRightCong _ hu' =>
          exact ihu _ hu' (taitComputable_step hu hu')
            (taitComputable_rtg hbu (rtg_subst0_right b hu'))
private theorem tait_lam (b : Tm (σ :: Γ) τ)
    (hb : ∀ {Δ} (ρ : Ren Γ Δ) (u : Tm Δ σ), TC u → TC ((b.rename (renLift ρ)).subst0 u)) :
    TC (.lam b) := by
  have hb_self : TC b := by
    have h0 := hb renShift v0 (taitComputable_of_neutral trivial fun _ h ↦ by cases h)
    rwa [show (b.rename (renLift renShift)).subst0 v0 = b from by
      simp only [GodelSystemTTerm.subst0, subst_rename]
      rw [show (⟨fun v ↦ substCons v0 substId (renLift renShift v)⟩ : Sub _ _) = substId
        from by ext _ v; cases v <;> rfl]; exact GodelSystemTTerm.subst_id b] at h0
  exact fun _ ρ u hu ↦ tait_beta _ (acc_rename (renLift ρ) (taitComputable_acc hb_self)) u
    (taitComputable_acc hu) hu (hb ρ u hu)
private def NatSubStep (m n : Tm Γ .nat) : Prop := Step n m ∨ n = .succ m
private theorem acc_natSubStep_aux : ∀ {σ} (t : Tm Γ σ) (hσ : σ = .nat),
    (∀ m, Step (hσ ▸ t) m → Acc NatSubStep m) → Acc NatSubStep (hσ ▸ t)
  | _, .succ k, rfl, ih' => ⟨_, fun m hm ↦ hm.elim (ih' m) fun h ↦ by
      cases h
      exact acc_natSubStep_aux k rfl fun _ hm' ↦ Acc.inv (ih' _ (.succCong hm')) (.inr rfl)⟩
  | _, .var _, rfl, ih' | _, .zero, rfl, ih' | _, .recursor _ _ _, rfl, ih'
  | _, .app _ _, rfl, ih' => ⟨_, fun m hm ↦ hm.elim (ih' m) fun h ↦ by cases h⟩
  | _, .lam _, hσ, _ => nomatch hσ
private theorem acc_natSubStep_of_acc_step {n : Tm Γ .nat} (h : Acc (fun b a ↦ Step a b) n) :
    Acc NatSubStep n := by induction h with | intro n _ ih => exact acc_natSubStep_aux n rfl ih
private theorem tait_recursor {n : Tm Γ .nat} (hR : Acc NatSubStep n) :
    ∀ (z : Tm Γ σ) (s : Tm Γ (.arrow .nat (.arrow σ σ))), TC z → TC s → TC (.recursor z s n) := by
  induction hR with | intro n hRn ihR =>
    intro z s hz hs; have hzacc := taitComputable_acc hz
    revert s hz; induction hzacc with | intro z _ ihz =>
      intro s hz hs; have hsacc := taitComputable_acc (σ := .arrow .nat (.arrow σ σ)) hs
      revert hs; induction hsacc with | intro s _ ihs =>
        intro hs; change TC s at hs; refine taitComputable_of_neutral trivial fun w hw ↦ ?_
        cases hw with
        | iotaZero => exact hz
        | iotaSucc _ _ k =>
            have hs1 : TC (.app s k) := GodelSystemTTerm.rename_id s ▸ hs renId k
              (Subrelation.accessible (fun h ↦ .inl h) (hRn k (.inr rfl)))
            exact GodelSystemTTerm.rename_id (.app s k) ▸ hs1 renId _ (ihR k (.inr rfl) z s hz hs)
        | recZeroCong _ _ hz' => exact ihz _ hz' s (taitComputable_step hz hz') hs
        | recStepCong _ _ hs' =>
            exact ihs _ hs' (taitComputable_step (σ := .arrow .nat (.arrow σ σ)) hs hs')
        | recNatCong _ _ hn' => exact ihR _ (.inl hn') z s hz hs
/-- Fundamental Theorem of Tait's logical predicate. -/
theorem taitComputable_subst (t : GodelSystemTTerm Γ σ) {θ : SystemTSubst Γ Δ}
    (hθ : ∀ {τ} (v : SystemTVar Γ τ), TaitComputable (θ v)) : TaitComputable (t.subst θ) := by
  induction t generalizing Δ with
  | var v => exact hθ v | zero => exact ⟨_, fun _ h ↦ by cases h⟩
  | succ a ih =>
      have hn := ih hθ; rw [taitComputable_nat_iff] at hn ⊢; dsimp only [GodelSystemTTerm.subst]
      revert hn; generalize a.subst θ = m; intro hm; induction hm with | intro _ _ ihs =>
        exact ⟨_, fun _ hw ↦ by cases hw with | succCong h => exact ihs _ h⟩
  | recursor _ _ _ ihz ihs ihn =>
      exact tait_recursor (acc_natSubStep_of_acc_step (taitComputable_acc (ihn hθ))) _ _
        (ihz hθ) (ihs hθ)
  | lam b ih =>
      refine tait_lam (b.subst (substLift θ)) fun {_} ρ u hu ↦ ?_
      simp only [GodelSystemTTerm.subst0, rename_subst, subst_comp]; refine ih fun {_} v ↦ ?_
      cases v with
      | vz => exact hu
      | vs v =>
          change TC ((((θ v).rename renShift).rename (renLift ρ)).subst (substCons u substId))
          rw [rename_comp, subst_rename, show (⟨fun w ↦ substCons u substId
            (renComp (renLift ρ) renShift w)⟩ : Sub Δ _) = substOfRen ρ from by ext _ _; rfl,
            subst_of_ren]; exact (hθ v).rename ρ
  | app f u ihf ihu => simpa [GodelSystemTTerm.subst] using (ihf hθ) renId (u.subst θ) (ihu hθ)
end
/-- Every System `T` term is strongly normalizing (`Relation.IsTerminating SystemTStep`). -/
theorem systemT_isTerminating (Γ : List SystemTType) (σ : SystemTType) :
    Relation.IsTerminating (SystemTStep (Γ := Γ) (σ := σ)) :=
  Relation.isTerminating_iff.mpr ⟨fun t ↦ taitComputable_acc <| by
    simpa using taitComputable_subst t (θ := substId)
      fun _ ↦ taitComputable_of_neutral trivial fun _ h ↦ by cases h⟩
/-- Single-step `βι`-reduction on System `T` is locally confluent. -/
theorem systemT_isLocallyConfluent (Γ : List SystemTType) (σ : SystemTType) :
    Relation.IsLocallyConfluent (SystemTStep (Γ := Γ) (σ := σ)) := by
  let lJ {Γ₁ Γ₂ α β} (f : Tm Γ₁ α → Tm Γ₂ β) (hf : ∀ {x y}, Step x y → Step (f x) (f y)) {y z} :
      Relation.Joinable Step y z → Relation.Joinable Step (f y) (f z) :=
    fun ⟨w, h₁, h₂⟩ ↦ ⟨f w, h₁.lift f fun _ _ ↦ hf, h₂.lift f fun _ _ ↦ hf⟩
  let d {Γ₁ α} {x y w : Tm Γ₁ α} (a : Step x w) (b : Step y w) : Relation.Joinable Step x y :=
    ⟨_, .single a, .single b⟩
  let t2 {Γ₁ α} {x y m w : Tm Γ₁ α} (s1 : Step x m) (s2 : Step m w) (s3 : Step y w) :
      Relation.Joinable Step x y := ⟨_, .trans (.single s1) (.single s2), .single s3⟩
  let sym {Γ₁ α} {x y : Tm Γ₁ α} : Relation.Joinable Step x y → Relation.Joinable Step y x :=
    fun ⟨w, a, b⟩ ↦ ⟨w, b, a⟩
  let aL := @SystemTStep.appLeftCong; let aR := @SystemTStep.appRightCong
  let cZ := @SystemTStep.recZeroCong; let cS := @SystemTStep.recStepCong
  let cN := @SystemTStep.recNatCong
  intro a b c hab hac; induction hab with
  | beta b₀ _ => cases hac with
    | beta => exact .refl _ _
    | appLeftCong _ hf => cases hf with | lamCong hb' => exact d (step_subst _ hb') (.beta _ _)
    | appRightCong _ hu' => exact ⟨_, rtg_subst0_right b₀ hu', .single (.beta _ _)⟩
  | iotaZero => cases hac with
    | iotaZero => exact .refl _ _ | recZeroCong _ _ hz => exact d hz (.iotaZero _ _)
    | recStepCong => exact ⟨_, .refl, .single (.iotaZero _ _)⟩ | recNatCong _ _ hn => cases hn
  | iotaSucc z s k => cases hac with
    | iotaSucc => exact .refl _ _
    | recZeroCong _ _ hz => exact d (aR _ (cZ s k hz)) (.iotaSucc _ _ _)
    | recStepCong _ _ hs => exact t2 (aL _ (aL _ hs)) (aR _ (cS z k hs)) (.iotaSucc _ _ _)
    | recNatCong _ _ hn => cases hn with
      | succCong hk => exact t2 (aL _ (aR _ hk)) (aR _ (cN z s hk)) (.iotaSucc _ _ _)
  | succCong _ ih => cases hac with | succCong hn' => exact lJ _ .succCong (ih _ hn')
  | recZeroCong s n hz ih => cases hac with
    | iotaZero => exact d (.iotaZero _ _) hz | recZeroCong _ _ hz' => exact lJ _ (cZ s n) (ih _ hz')
    | iotaSucc => exact d (.iotaSucc _ _ _) (aR _ (cZ _ _ hz))
    | recStepCong _ _ hs' => exact d (cS _ _ hs') (cZ _ _ hz)
    | recNatCong _ _ hn' => exact d (cN _ _ hn') (cZ _ _ hz)
  | recStepCong z n hs ih => cases hac with
    | iotaZero => exact ⟨_, .single (.iotaZero _ _), .refl⟩
    | iotaSucc => exact sym (t2 (aL _ (aL _ hs)) (aR _ (cS _ _ hs)) (.iotaSucc _ _ _))
    | recZeroCong _ _ hz' => exact d (cZ _ _ hz') (cS _ _ hs)
    | recStepCong _ _ hs' => exact lJ _ (cS z n) (ih _ hs')
    | recNatCong _ _ hn' => exact d (cN _ _ hn') (cS _ _ hs)
  | recNatCong z s hn ih => cases hac with
    | iotaZero => cases hn | recZeroCong _ _ hz' => exact d (cZ _ _ hz') (cN _ _ hn)
    | iotaSucc => cases hn with
      | succCong hk => exact sym (t2 (aL _ (aR _ hk)) (aR _ (cN _ _ hk)) (.iotaSucc _ _ _))
    | recStepCong _ _ hs' => exact d (cS _ _ hs') (cN _ _ hn)
    | recNatCong _ _ hn' => exact lJ _ (cN z s) (ih _ hn')
  | lamCong _ ih => cases hac with | lamCong hb' => exact lJ _ .lamCong (ih _ hb')
  | appLeftCong u hf ih => cases hac with
    | beta _ _ => cases hf with | lamCong hb' => exact d (.beta _ _) (step_subst _ hb')
    | appLeftCong _ hf' => exact lJ _ (aL u) (ih _ hf')
    | appRightCong _ hu' => exact d (aR _ hu') (aL _ hf)
  | appRightCong f hu ih => cases hac with
    | beta _ _ => exact ⟨_, .single (.beta _ _), rtg_subst0_right _ hu⟩
    | appLeftCong _ hf' => exact d (aL _ hf') (aR _ hu)
    | appRightCong _ hu' => exact lJ _ (aR f) (ih _ hu')
/-- **Tait–Newman Strong Normalization and Church–Rosser Theorem for System `T`**. -/
theorem systemT_taitComputability_strongNormalize (Γ : List SystemTType) (σ : SystemTType) :
    Relation.IsTerminating (SystemTStep (Γ := Γ) (σ := σ)) ∧
      Relation.IsConfluent (SystemTStep (Γ := Γ) (σ := σ)) ∧
      Relation.IsChurchRosser (SystemTStep (Γ := Γ) (σ := σ)) ∧
      (∀ t : GodelSystemTTerm Γ σ, ∃ nf, Relation.HasNormalForm SystemTStep t nf ∧
        ∀ nf', Relation.HasNormalForm SystemTStep t nf' → nf = nf') :=
  have ht := systemT_isTerminating Γ σ; have hl := systemT_isLocallyConfluent Γ σ
  ⟨ht, Relation.isConfluent_of_isTerminating_of_isLocallyConfluent ht hl,
    Relation.isChurchRosser_of_isTerminating_of_isLocallyConfluent ht hl, fun t ↦
      let ⟨nf, hnf⟩ := Relation.exists_hasNormalForm_of_isTerminating ht t
      ⟨nf, hnf, fun _ h' ↦
        Relation.normalForm_unique_of_isTerminating_of_isLocallyConfluent ht hl hnf h'⟩⟩
/-! ## Section 3: Gödel's Dialectica Interpretation and `Π^0_2` Extraction -/
/-- Formulas of `WE-HA^ω` in typing context `Γ`. -/
inductive HAOmegaFormula : List SystemTType → Type where
  | eq {Γ} : GodelSystemTTerm Γ .nat → GodelSystemTTerm Γ .nat → HAOmegaFormula Γ
  | bot {Γ} : HAOmegaFormula Γ | and {Γ} : HAOmegaFormula Γ → HAOmegaFormula Γ → HAOmegaFormula Γ
  | or {Γ} : HAOmegaFormula Γ → HAOmegaFormula Γ → HAOmegaFormula Γ
  | imp {Γ} : HAOmegaFormula Γ → HAOmegaFormula Γ → HAOmegaFormula Γ
  | all {Γ} (σ : SystemTType) : HAOmegaFormula (σ :: Γ) → HAOmegaFormula Γ
  | ex {Γ} (σ : SystemTType) : HAOmegaFormula (σ :: Γ) → HAOmegaFormula Γ
private abbrev Fm := HAOmegaFormula
/-- Extensional equality `s =_σ t` defined inductively at higher types. -/ @[expose] def extEq {Γ} :
    (σ : SystemTType) → GodelSystemTTerm Γ σ → GodelSystemTTerm Γ σ → HAOmegaFormula Γ
  | .nat, s, t => .eq s t
  | .arrow σ τ, s, t => .all σ (extEq τ (.app s.weaken (.var .vz)) (.app t.weaken (.var .vz)))
section
variable {Γ Δ Θ : List SystemTType} {σ τ : SystemTType}
/-- Negation `¬ A := A → ⊥`. -/ @[reducible, expose] def HAOmegaFormula.neg (A : HAOmegaFormula Γ) :
    HAOmegaFormula Γ := .imp A .bot
/-- Simultaneous substitution in a formula. -/ @[expose] def HAOmegaFormula.subst :
    {Γ : List SystemTType} → HAOmegaFormula Γ → ∀ {Δ}, SystemTSubst Γ Δ → HAOmegaFormula Δ
  | _, .eq s t, _, θ => .eq (s.subst θ) (t.subst θ) | _, .bot, _, _ => .bot
  | _, .and A B, _, θ => .and (A.subst θ) (B.subst θ)
  | _, .or A B, _, θ => .or (A.subst θ) (B.subst θ)
  | _, .imp A B, _, θ => .imp (A.subst θ) (B.subst θ)
  | _, .all σ A, _, θ => .all σ (A.subst (substLift θ))
  | _, .ex σ A, _, θ => .ex σ (A.subst (substLift θ))
/-- Renaming free variables in a formula. -/ @[reducible, expose] def HAOmegaFormula.rename
    (A : HAOmegaFormula Γ) (ρ : SystemTRen Γ Δ) : HAOmegaFormula Δ := A.subst (substOfRen ρ)
/-- Weaken a formula at index `0`. -/ @[reducible, expose] def HAOmegaFormula.weaken
    (A : HAOmegaFormula Γ) : HAOmegaFormula (σ :: Γ) := A.rename renShift
/-- Single-variable substitution at index `0`. -/ @[reducible, expose] def HAOmegaFormula.subst0
    (A : HAOmegaFormula (σ :: Γ)) (u : GodelSystemTTerm Γ σ) : HAOmegaFormula Γ :=
  A.subst (substCons u substId)
/-- Standard Tarskian truth interpretation of a formula in environment `ρ`. -/ @[expose, simp]
def HAOmegaFormula.eval : {Γ : List SystemTType} → HAOmegaFormula Γ → SystemTEnv Γ → Prop
  | _, .eq s t, ρ => s.eval ρ = t.eval ρ | _, .bot, _ => False
  | _, .and A B, ρ => A.eval ρ ∧ B.eval ρ | _, .or A B, ρ => A.eval ρ ∨ B.eval ρ
  | _, .imp A B, ρ => A.eval ρ → B.eval ρ | _, .all σ A, ρ => ∀ x : σ.eval, A.eval (envCons x ρ)
  | _, .ex σ A, ρ => ∃ x : σ.eval, A.eval (envCons x ρ)
private theorem evalSubst_substLift (θ : Sub Γ Δ) (a : σ.eval) (ρ : Env Δ) :
    evalSubst (substLift θ) (eC a ρ) = eC a (evalSubst θ ρ) := by
  ext _ v; cases v with | vz => rfl | vs _ => simp [evalSubst, substLift, eval_rename, renShift]
theorem HAOmegaFormula.eval_subst (θ : SystemTSubst Γ Δ) (A : HAOmegaFormula Γ) (ρ : SystemTEnv Δ) :
    (A.subst θ).eval ρ ↔ A.eval (evalSubst θ ρ) := by
  induction A generalizing Δ with
  | eq _ _ => simp [HAOmegaFormula.subst, GodelSystemTTerm.eval_subst] | bot => rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp only [subst, eval, ih₁, ih₂]
  | all _ _ ih => exact forall_congr' fun _ ↦ by rw [ih, evalSubst_substLift]
  | ex _ _ ih => exact exists_congr fun _ ↦ by rw [ih, evalSubst_substLift]
private theorem eval_fm_rename (r : Ren Γ Δ) (A : Fm Γ) (ρ : Env Δ) :
    (A.rename r).eval ρ ↔ A.eval ⟨fun v ↦ ρ (r v)⟩ := HAOmegaFormula.eval_subst (substOfRen r) A ρ
theorem HAOmegaFormula.eval_subst0 (A : HAOmegaFormula (σ :: Γ)) (u : GodelSystemTTerm Γ σ)
    (ρ : SystemTEnv Γ) : (A.subst0 u).eval ρ ↔ A.eval (envCons (u.eval ρ) ρ) := by
  rw [HAOmegaFormula.eval_subst]; exact iff_of_eq (congrArg A.eval (by ext _ v; cases v <;> rfl))
/-- Boolean check for quantifier-free formulas. -/ @[expose] def HAOmegaFormula.isQF :
    {Γ : List SystemTType} → HAOmegaFormula Γ → Bool
  | _, .eq _ _ | _, .bot => true | _, .and A B | _, .or A B | _, .imp A B => A.isQF && B.isQF
  | _, .all _ _ | _, .ex _ _ => false
theorem HAOmegaFormula.isQF_subst (θ : SystemTSubst Γ Δ) (A : HAOmegaFormula Γ) :
    (A.subst θ).isQF = A.isQF := by
  induction A generalizing Δ <;> simp_all [HAOmegaFormula.isQF, HAOmegaFormula.subst]
/-- Boolean check for purely universal prenex formulas `∀ x̄, A_qf` (`IP_∀` premises). -/ @[expose]
def HAOmegaFormula.isUniversal : {Γ : List SystemTType} → HAOmegaFormula Γ → Bool
  | _, .all _ A => A.isUniversal | _, A => A.isQF
theorem eval_extEq_iff (σ : SystemTType) (s t : GodelSystemTTerm Γ σ) (ρ : SystemTEnv Γ) :
    (extEq σ s t).eval ρ ↔ s.eval ρ = t.eval ρ := by
  induction σ generalizing Γ with
  | nat => rfl
  | arrow _ _ _ ih => simp only [extEq, HAOmegaFormula.eval, ih, GodelSystemTTerm.eval,
      envCons_vz, eval_weaken]; exact ⟨funext, congrFun⟩
/-- System `T` characteristic term for quantifier-free formulas, returning `0` iff true. -/
@[expose] def qfCharTerm : {Γ : List SystemTType} → HAOmegaFormula Γ → GodelSystemTTerm Γ .nat
  | _, .eq s t => .app (.app eqBoolTerm s) t | _, .bot => .succ .zero
  | _, .and A B => .app (.app addTerm (qfCharTerm A)) (qfCharTerm B)
  | _, .or A B => .app (.app mulTerm (qfCharTerm A)) (qfCharTerm B)
  | _, .imp A B => .app (.app (.app ifZeroTerm (qfCharTerm A)) (qfCharTerm B)) .zero
  | _, .all _ _ | _, .ex _ _ => .zero
theorem qfCharTerm_eq_zero_iff {A : HAOmegaFormula Γ} (hA : A.isQF = true) (ρ : SystemTEnv Γ) :
    (qfCharTerm A).eval ρ = 0 ↔ A.eval ρ := by
  induction A with
  | eq s t => exact eqBoolTerm_eq_zero_iff ρ (s.eval ρ) (t.eval ρ) | bot => simp [qfCharTerm]
  | and _ _ ihA ihB | or _ _ ihA ihB =>
      simp only [HAOmegaFormula.isQF, Bool.and_eq_true] at hA; simp [qfCharTerm, ihA hA.1, ihB hA.2]
  | imp A _ ihA ihB =>
      simp only [HAOmegaFormula.isQF, Bool.and_eq_true] at hA
      simp only [qfCharTerm, GodelSystemTTerm.eval, eval_ifZeroTerm, HAOmegaFormula.eval,
        ← ihA hA.1, ← ihB hA.2]; by_cases h : (qfCharTerm A).eval ρ = 0 <;> simp [h]
  | all _ _ | ex _ _ => simp [HAOmegaFormula.isQF] at hA
/-! ### Single-Type Dialectica Translation -/
/-- Witness and counter-witness System `T` types `(dialPosType A, dialNegType A)` for `A^D`. -/
@[reducible, expose] def dialTypes : {Γ : List SystemTType} → HAOmegaFormula Γ →
    SystemTType × SystemTType
  | _, .eq _ _ | _, .bot => (.nat, .nat)
  | _, .and A B =>
      (prodType (dialTypes A).1 (dialTypes B).1, prodType (dialTypes A).2 (dialTypes B).2)
  | _, .or A B => (prodType .nat (prodType (dialTypes A).1 (dialTypes B).1),
      prodType (dialTypes A).2 (dialTypes B).2)
  | _, .imp A B => (prodType (.arrow (dialTypes A).1 (dialTypes B).1)
        (.arrow (dialTypes A).1 (.arrow (dialTypes B).2 (dialTypes A).2)),
      prodType (dialTypes A).1 (dialTypes B).2)
  | _, .all σ A => (.arrow σ (dialTypes A).1, prodType σ (dialTypes A).2)
  | _, .ex σ A => (prodType σ (dialTypes A).1, (dialTypes A).2)
/-- Positive witness type in `A^D`. -/ @[reducible, expose] def dialPosType (A : HAOmegaFormula Γ) :
    SystemTType := (dialTypes A).1
/-- Negative counter-witness type in `A^D`. -/ @[reducible, expose] def dialNegType
    (A : HAOmegaFormula Γ) : SystemTType := (dialTypes A).2
private abbrev dP := @dialPosType
private abbrev dN := @dialNegType
private abbrev pT := @pairTerm
private abbrev fT := @fstTerm
private abbrev sT := @sndTerm
private abbrev pV := @pairVal
private abbrev fV := @fstVal
private abbrev sV := @sndVal
@[simp] private theorem eS_cons (u : Tm Δ σ) (θ : Sub Γ Δ) (ρ : Env Δ) :
    evalSubst (substCons u θ) ρ = eC (u.eval ρ) (evalSubst θ ρ) := by ext _ v; cases v <;> rfl
@[simp] private theorem eS_id (ρ : Env Γ) : evalSubst substId ρ = ρ := rfl
@[simp] private theorem eS_ren (r : Ren Γ Δ) (ρ : Env Δ) :
    evalSubst (substOfRen r) ρ = ⟨fun v ↦ ρ (r v)⟩ := rfl
@[simp] private theorem eS_d2 {σ₁ σ₂ : Ty} (x : σ₂.eval) (y : σ₁.eval) (ρ : Env Γ) :
    evalSubst drop2 (eC y (eC x ρ)) = ρ := rfl
@[simp] private theorem eS_d3 {σ₁ σ₂ σ₃ : Ty} (x : σ₃.eval) (y : σ₂.eval) (z : σ₁.eval)
    (ρ : Env Γ) : evalSubst drop3 (eC z (eC y (eC x ρ))) = ρ := rfl
private def castVal {α β : Ty} (h : α = β) (x : α.eval) : β.eval := h ▸ x
private def castTerm (h : σ = τ) (t : Tm Γ σ) : Tm Γ τ := h ▸ t
@[simp] private theorem eval_castTerm (h : σ = τ) (t : Tm Γ σ) (ρ : Env Γ) :
    (castTerm h t).eval ρ = castVal h (t.eval ρ) := by cases h; rfl
@[simp] private theorem castVal_rfl (z : σ.eval) : castVal rfl z = z := rfl
@[simp] private theorem castVal_symm (h1 : σ = τ) (h2 : τ = σ) (z : σ.eval) :
    castVal h2 (castVal h1 z) = z := by cases h1; rfl
private theorem castVal_trans {α β γ : Ty} (h1 : α = β) (h2 : β = γ) (z : α.eval) :
    castVal h2 (castVal h1 z) = castVal (h1.trans h2) z := by cases h1; cases h2; rfl
private theorem fsVC {σ₁ σ₁' τ₁ τ₁'} (h₁ : σ₁ = σ₁') (h₂ : τ₁ = τ₁') (p : (prodType σ₁ τ₁).eval) :
    fV (castVal (congrArg₂ prodType h₁ h₂) p) = castVal h₁ (fV p) ∧
    sV (castVal (congrArg₂ prodType h₁ h₂) p) = castVal h₂ (sV p) := by
  cases h₁; cases h₂; exact ⟨rfl, rfl⟩
private theorem aC {α α' β β'} (h₁ : α = α') (h₂ : β = β')
    {h : SystemTType.arrow α β = .arrow α' β'} (f : (SystemTType.arrow α β).eval) (x : α.eval) :
    (castVal h f) (castVal h₁ x) = castVal h₂ (f x) := by cases h₁; cases h₂; rfl
private def dialSub {σ₁ σ₂ τ₁ τ₂} (ty : Tm (τ₁ :: τ₂ :: Γ) σ₁) (tx : Tm (τ₁ :: τ₂ :: Γ) σ₂) :
    Sub (σ₁ :: σ₂ :: Γ) (τ₁ :: τ₂ :: Γ) := substCons ty (substCons tx drop2)
/-- Quantifier-free matrix `A_D` in context `dialNegType A :: dialPosType A :: Γ`. -/
def dialMatrix : {Γ : List SystemTType} → (A : HAOmegaFormula Γ) →
    HAOmegaFormula (dialNegType A :: dialPosType A :: Γ)
  | _, .eq s t => (HAOmegaFormula.eq s t).weaken.weaken | _, .bot => .bot
  | _, .and A B => .and ((dialMatrix A).subst (dialSub (fT v0) (fT v1)))
      ((dialMatrix B).subst (dialSub (sT v0) (sT v1)))
  | _, .or A B => .and (.imp (.eq (fT v1) .zero)
        ((dialMatrix A).subst (dialSub (fT v0) (fT (sT v1)))))
      (.imp (.neg (.eq (fT v1) .zero)) ((dialMatrix B).subst (dialSub (sT v0) (sT (sT v1)))))
  | _, .imp A B => .imp ((dialMatrix A).subst (dialSub (.app (.app (sT v1) (fT v0)) (sT v0))
        (fT v0))) ((dialMatrix B).subst (dialSub (sT v0) (.app (fT v1) (fT v0))))
  | _, .all _ A => (dialMatrix A).subst (substCons (sT v0) (substCons (.app v1 (fT v0))
      (substCons (fT v0) drop2)))
  | _, .ex _ A => (dialMatrix A).subst (substCons v0 (substCons (sT v1) (substCons (fT v1) drop2)))
private abbrev isQs := @HAOmegaFormula.isQF_subst
theorem isQF_dialMatrix (A : HAOmegaFormula Γ) : (dialMatrix A).isQF = true := by
  induction A with
  | eq _ _ | bot => rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
      simp [dialMatrix, HAOmegaFormula.isQF, HAOmegaFormula.neg, isQs, ih₁, ih₂]
  | all _ _ ih | ex _ _ ih => simp [dialMatrix, isQs, ih]
private abbrev dM := @dialMatrix
private abbrev feS := @HAOmegaFormula.eval_subst
private theorem dM_eq (s t : Tm Γ .nat) (y x ρ) : (dM (.eq s t)).eval (eC y (eC x ρ)) ↔
    s.eval ρ = t.eval ρ := by simp [dM, dialMatrix, eval_fm_rename, renShift]
private theorem dM_and (A B : Fm Γ) (y x ρ) : (dM (.and A B)).eval (eC y (eC x ρ)) ↔
    (dM A).eval (eC (fV y) (eC (fV x) ρ)) ∧ (dM B).eval (eC (sV y) (eC (sV x) ρ)) := by
  simp [dM, dialMatrix, dialSub, feS]
private theorem dM_or (A B : Fm Γ) (y x ρ) : (dM (.or A B)).eval (eC y (eC x ρ)) ↔
    (fV x = 0 → (dM A).eval (eC (fV y) (eC (fV (sV x)) ρ))) ∧
    (fV x ≠ 0 → (dM B).eval (eC (sV y) (eC (sV (sV x)) ρ))) := by
  simp [dM, dialMatrix, dialSub, HAOmegaFormula.neg, feS]
private theorem dM_imp (A B : Fm Γ) (y x ρ) : (dM (.imp A B)).eval (eC y (eC x ρ)) ↔
    ((dM A).eval (eC (sV x (fV y) (sV y)) (eC (fV y) ρ)) →
      (dM B).eval (eC (sV y) (eC (fV x (fV y)) ρ))) := by simp [dM, dialMatrix, dialSub, feS]
private theorem dM_all (A : Fm (σ :: Γ)) (y x ρ) : (dM (.all σ A)).eval (eC y (eC x ρ)) ↔
    (dM A).eval (eC (sV y) (eC (x (fV y)) (eC (fV y) ρ))) := by simp [dM, dialMatrix, feS]
private theorem dM_ex (A : Fm (σ :: Γ)) (y x ρ) : (dM (.ex σ A)).eval (eC y (eC x ρ)) ↔
    (dM A).eval (eC y (eC (sV x) (eC (fV x) ρ))) := by simp [dM, dialMatrix, feS]
private theorem dT_s (θ : Sub Γ Δ) (A : Fm Γ) : dialTypes (A.subst θ) = dialTypes A := by
  induction A generalizing Δ <;> simp_all [HAOmegaFormula.subst]
private theorem dP_s (θ : Sub Γ Δ) (A : Fm Γ) : dP (A.subst θ) = dP A := congrArg (·.1) (dT_s θ A)
private theorem dN_s (θ : Sub Γ Δ) (A : Fm Γ) : dN (A.subst θ) = dN A := congrArg (·.2) (dT_s θ A)
private theorem dM_subst (A : Fm Γ) (θ : Sub Γ Δ) (ρ : Env Δ) (y : (dN (A.subst θ)).eval)
    (x : (dP (A.subst θ)).eval) : (dM (A.subst θ)).eval (eC y (eC x ρ)) ↔
      (dM A).eval (eC (castVal (dN_s θ A) y) (eC (castVal (dP_s θ A) x) (evalSubst θ ρ))) := by
  suffices ∀ {Γ Δ} (A : Fm Γ) (θ : Sub Γ Δ) (ρ : Env Δ) y x (hN : dN (A.subst θ) = dN A)
      (hP : dP (A.subst θ) = dP A), (dM (A.subst θ)).eval (eC y (eC x ρ)) ↔
      (dM A).eval (eC (castVal hN y) (eC (castVal hP x) (evalSubst θ ρ))) from this A θ ρ y x _ _
  intro Γ Δ A; induction A generalizing Δ with
  | bot => intros; rfl
  | eq _ _ => intro θ ρ y x hN hP; dsimp only [HAOmegaFormula.subst] at y x hN hP ⊢
              simp only [dM_eq, GodelSystemTTerm.eval_subst]
  | and A B ihA ihB =>
      intro θ ρ y x hN hP; dsimp only [HAOmegaFormula.subst] at y x hN hP ⊢; simp only [dM_and]
      have h1 := fsVC (dN_s θ A) (dN_s θ B) y; have h2 := fsVC (dP_s θ A) (dP_s θ B) x
      rw [h1.1, h1.2, h2.1, h2.2]; exact and_congr (ihA θ ρ _ _ _ _) (ihB θ ρ _ _ _ _)
  | or A B ihA ihB =>
      intro θ ρ y x hN hP; dsimp only [HAOmegaFormula.subst] at y x hN hP ⊢; simp only [dM_or]
      have h0 := fsVC (rfl : SystemTType.nat = .nat) (congrArg₂ prodType (dP_s θ A) (dP_s θ B)) x
      have h1 := fsVC (dP_s θ A) (dP_s θ B) (sV x); have h2 := fsVC (dN_s θ A) (dN_s θ B) y
      rw [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]
      exact and_congr (imp_congr_right fun _ ↦ ihA θ ρ _ _ _ _)
        (imp_congr_right fun _ ↦ ihB θ ρ _ _ _ _)
  | imp A B ihA ihB =>
      intro θ ρ y x hN hP; dsimp only [HAOmegaFormula.subst] at y x hN hP ⊢; simp only [dM_imp]
      have hU := congrArg₂ SystemTType.arrow (dP_s θ A) (dP_s θ B)
      have hY := congrArg₂ SystemTType.arrow (dN_s θ B) (dN_s θ A)
      have h1 := fsVC (dP_s θ A) (dN_s θ B) y
      have h2 := fsVC hU (congrArg₂ SystemTType.arrow (dP_s θ A) hY) x
      rw [h1.1, h1.2, h2.1, h2.2, aC (dP_s θ A) (dP_s θ B), aC (dP_s θ A) hY,
        aC (dN_s θ B) (dN_s θ A)]; exact imp_congr (ihA θ ρ _ _ _ _) (ihB θ ρ _ _ _ _)
  | all σ A ih =>
      intro θ ρ y x hN hP; dsimp only [HAOmegaFormula.subst] at y x hN hP ⊢; simp only [dM_all]
      have h1 := fsVC (rfl : σ = σ) (dN_s (substLift θ) A) y
      rw [h1.1, h1.2, aC (rfl : σ = σ) (dP_s (substLift θ) A)]
      simpa [evalSubst_substLift] using ih (substLift θ) (eC (fV y) ρ) (sV y) (x (fV y)) _ _
  | ex σ A ih =>
      intro θ ρ y x hN hP; dsimp only [HAOmegaFormula.subst] at y x hN hP ⊢; simp only [dM_ex]
      have h1 := fsVC (rfl : σ = σ) (dP_s (substLift θ) A) x; rw [h1.1, h1.2]
      simpa [evalSubst_substLift] using ih (substLift θ) (eC (fV x) ρ) y (sV x) _ _
private theorem dM_subst0 (A : Fm (σ :: Γ)) (u : Tm Γ σ) (ρ : Env Γ) (y x) :
    (dM (A.subst0 u)).eval (eC y (eC x ρ)) ↔
      (dM A).eval (eC (castVal (dN_s _ A) y) (eC (castVal (dP_s _ A) x) (eC (u.eval ρ) ρ))) := by
  simpa using dM_subst A (substCons u substId) ρ y x
private theorem dM_weaken (A : Fm Γ) (a : σ.eval) (ρ : Env Γ) (y x) :
    (dM (A.weaken (σ := σ))).eval (eC y (eC x (eC a ρ))) ↔
      (dM A).eval (eC (castVal (dN_s _ A) y) (eC (castVal (dP_s _ A) x) ρ)) :=
  dM_subst A (substOfRen renShift) (eC a ρ) y x
private def uDP : {Γ : List Ty} → (A : Fm Γ) → Tm Γ (dP A)
  | _, .eq _ _ | _, .bot => .zero | _, .and A B => pT (uDP A) (uDP B)
  | _, .or A B => pT (qfCharTerm A) (pT (uDP A) (uDP B))
  | _, .imp A B => pT (.lam (uDP B).weaken) (.lam (.lam (qDN A).weaken.weaken))
  | _, .all _ A => .lam (uDP A) | _, .ex _ _ => defaultTerm _
where
  qDN : {Γ : List Ty} → (A : Fm Γ) → Tm Γ (dN A)
  | _, .eq _ _ | _, .bot => .zero | _, .and A B | _, .or A B => pT (qDN A) (qDN B)
  | _, .imp A B => pT (uDP A) (qDN B) | _, .all _ _ | _, .ex _ _ => defaultTerm _
private abbrev qDN := @uDP.qDN
private def uFN : {Γ : List Ty} → (A : Fm Γ) → Tm (dN A :: Γ) (dN A)
  | _, .all _ A => pT (fT v0)
      ((uFN A).subst (substCons (sT v0) (substCons (fT v0) (substOfRen renShift))))
  | _, A => (qDN A).weaken
private theorem qfDial_sound (A : Fm Γ) (hQF : A.isQF = true) (ρ : Env Γ) :
    (A.eval ρ → ∀ y, (dM A).eval (eC y (eC ((uDP A).eval ρ) ρ))) ∧
    (∀ x, (dM A).eval (eC ((qDN A).eval ρ) (eC x ρ)) → A.eval ρ) := by
  induction A with
  | eq _ _ => simp [dM_eq]
  | bot => exact ⟨False.elim, fun _ h ↦ h⟩
  | and _ _ ihA ihB =>
      rw [HAOmegaFormula.isQF, Bool.and_eq_true] at hQF
      obtain ⟨hA1, hA2⟩ := ihA hQF.1 ρ; obtain ⟨hB1, hB2⟩ := ihB hQF.2 ρ
      exact ⟨fun ⟨ha, hb⟩ y ↦ (dM_and ..).mpr (by simp [uDP, hA1 ha, hB1 hb]), fun x h ↦
        ⟨hA2 _ (by simpa [qDN, uDP.qDN] using ((dM_and ..).mp h).1),
          hB2 _ (by simpa [qDN, uDP.qDN] using ((dM_and ..).mp h).2)⟩⟩
  | or A _ ihA ihB =>
      rw [HAOmegaFormula.isQF, Bool.and_eq_true] at hQF
      obtain ⟨hA1, hA2⟩ := ihA hQF.1 ρ; obtain ⟨hB1, hB2⟩ := ihB hQF.2 ρ
      refine ⟨fun hab y ↦ (dM_or ..).mpr ⟨fun hc ↦ by
        have hc' : (qfCharTerm A).eval ρ = 0 := by simpa [uDP] using hc
        simpa [uDP] using hA1 ((qfCharTerm_eq_zero_iff hQF.1 ρ).mp hc') (fV y),
        fun hc ↦ hab.elim (fun ha ↦ absurd ((qfCharTerm_eq_zero_iff hQF.1 ρ).mpr ha) (by
          simpa [uDP] using hc)) (fun hb ↦ by simpa [uDP] using hB1 hb (sV y))⟩,
        fun x h ↦ by have h' := (dM_or ..).mp h; by_cases hc : fV x = 0
                     · exact .inl (hA2 _ (by simpa [qDN, uDP.qDN] using h'.1 hc))
                     · exact .inr (hB2 _ (by simpa [qDN, uDP.qDN] using h'.2 hc))⟩
  | imp A _ ihA ihB =>
      rw [HAOmegaFormula.isQF, Bool.and_eq_true] at hQF
      obtain ⟨hA1, hA2⟩ := ihA hQF.1 ρ; obtain ⟨hB1, hB2⟩ := ihB hQF.2 ρ
      exact ⟨fun hab y ↦ (dM_imp ..).mpr fun hA' ↦ by
          simpa [uDP] using hB1 (hab (hA2 _ (by simpa [uDP] using hA'))) (sV y),
        fun x h ha ↦ hB2 (fV x ((uDP A).eval ρ)) (by
          simpa [qDN, uDP.qDN] using (dM_imp ..).mp h (by simpa [qDN, uDP.qDN] using hA1 ha _))⟩
  | all _ _ | ex _ _ => simp [HAOmegaFormula.isQF] at hQF
private theorem univDial_sound (A : Fm Γ) (hU : A.isUniversal = true) (ρ : Env Γ) :
    (A.eval ρ → ∀ y, (dM A).eval (eC y (eC ((uDP A).eval ρ) ρ))) ∧
    (∀ x, (∀ y, (dM A).eval (eC y (eC x ρ))) → A.eval ρ) ∧
    (∀ y a', (dM A).eval (eC ((uFN A).eval (eC y ρ)) (eC a' ρ)) →
      (dM A).eval (eC y (eC ((uDP A).eval ρ) ρ))) := by
  induction A with
  | all _ _ ih => exact ⟨fun h y ↦ (dM_all ..).mpr (by
        simpa [uDP] using (ih hU (eC (fV y) ρ)).1 (h (fV y)) (sV y)),
      fun x h a ↦ (ih hU (eC a ρ)).2.1 (x a) fun v ↦ by simpa using (dM_all ..).mp (h (pV a v)),
      fun y a' h ↦ (dM_all ..).mpr (by
        simpa [uDP] using (ih hU (eC (fV y) ρ)).2.2 (sV y) _ (by
          simpa [uFN, GodelSystemTTerm.eval_subst, renShift] using (dM_all ..).mp h))⟩
  | eq _ _ | bot | and _ _ | or _ _ | imp _ _ | ex _ _ =>
      obtain ⟨h1, h2⟩ := qfDial_sound _ hU ρ
      exact ⟨h1, fun x h ↦ h2 x (h _), fun y a' h ↦ h1 (h2 a' (by simpa [uFN] using h)) y⟩
end
private theorem isUniversal_extEq {Γ} (σ : Ty) (s t : Tm Γ σ) :
    (extEq σ s t).isUniversal = true := by
  induction σ generalizing Γ with | nat => rfl | arrow _ _ _ ih => exact ih _ _
/-! ### `WE-HA^ω + AC + IP_∀ + MP^ω`, Classical `WE-PA^ω`, and Dialectica Soundness -/
/-- Provability in `WE-HA^ω + AC + IP_∀ + MP^ω` (`c = false`) and `WE-PA^ω` (`c = true`). -/
inductive OmegaProvable (c : Bool) : (Γ : List SystemTType) → HAOmegaFormula Γ → Prop where
  | imp_id {Γ} (A) : OmegaProvable c Γ (.imp A A)
  | exfalso {Γ} (A) : OmegaProvable c Γ (.imp .bot A)
  | eq_refl {Γ} (t) : OmegaProvable c Γ (.eq t t)
  | syl {Γ A B C} : OmegaProvable c Γ (.imp A B) → OmegaProvable c Γ (.imp B C) →
    OmegaProvable c Γ (.imp A C)
  | mp {Γ A B} : OmegaProvable c Γ (.imp A B) → OmegaProvable c Γ A → OmegaProvable c Γ B
  | export_ {Γ A B C} :
      OmegaProvable c Γ (.imp (.and A B) C) → OmegaProvable c Γ (.imp A (.imp B C))
  | import_ {Γ A B C} :
      OmegaProvable c Γ (.imp A (.imp B C)) → OmegaProvable c Γ (.imp (.and A B) C)
  | and_elim_l {Γ} (A B) : OmegaProvable c Γ (.imp (.and A B) A)
  | and_elim_r {Γ} (A B) : OmegaProvable c Γ (.imp (.and A B) B)
  | and_intro {Γ A B C} : OmegaProvable c Γ (.imp C A) → OmegaProvable c Γ (.imp C B) →
      OmegaProvable c Γ (.imp C (.and A B))
  | or_intro_l {Γ} (A B) : OmegaProvable c Γ (.imp A (.or A B))
  | or_intro_r {Γ} (A B) : OmegaProvable c Γ (.imp B (.or A B))
  | or_elim {Γ A B C} : OmegaProvable c Γ (.imp A C) → OmegaProvable c Γ (.imp B C) →
      OmegaProvable c Γ (.imp (.or A B) C)
  | all_elim {Γ σ} (A : HAOmegaFormula (σ :: Γ)) (u) :
      OmegaProvable c Γ (.imp (.all σ A) (A.subst0 u))
  | all_intro_imp {Γ σ B A} :
      OmegaProvable c (σ :: Γ) (.imp B.weaken A) → OmegaProvable c Γ (.imp B (.all σ A))
  | ex_intro {Γ σ} (A : HAOmegaFormula (σ :: Γ)) (u) :
      OmegaProvable c Γ (.imp (A.subst0 u) (.ex σ A))
  | ex_elim_imp {Γ σ A B} :
      OmegaProvable c (σ :: Γ) (.imp A B.weaken) → OmegaProvable c Γ (.imp (.ex σ A) B)
  | eq_subst {Γ} (A : HAOmegaFormula (.nat :: Γ)) (s t) :
      OmegaProvable c Γ (.imp (.eq s t) (.imp (A.subst0 s) (A.subst0 t)))
  | zero_ne_succ {Γ} (n) : OmegaProvable c Γ (.neg (.eq .zero (.succ n)))
  | succ_inj {Γ} (m n) : OmegaProvable c Γ (.imp (.eq (.succ m) (.succ n)) (.eq m n))
  | step_eq {Γ σ} {s t : GodelSystemTTerm Γ σ} : SystemTStep s t → OmegaProvable c Γ (extEq σ s t)
  | weak_ext {Γ σ} {A : HAOmegaFormula Γ} (hQF : A.isQF = true) {s t : GodelSystemTTerm Γ σ}
      (r : GodelSystemTTerm (σ :: Γ) .nat) : OmegaProvable c Γ (.imp A (extEq σ s t)) →
      OmegaProvable c Γ (.imp A (.eq (r.subst0 s) (r.subst0 t)))
  | ind {Γ} (A : HAOmegaFormula (.nat :: Γ)) :
      OmegaProvable c Γ (A.subst0 .zero) → OmegaProvable c (.nat :: Γ)
        (.imp A (A.subst (substCons (.succ (.var .vz)) (substOfRen renShift)))) →
      OmegaProvable c Γ (.all .nat A)
  | ac {Γ σ τ} (A : HAOmegaFormula (τ :: σ :: Γ)) (h : c = false) :
      OmegaProvable c Γ (.imp (.all σ (.ex τ A)) (.ex (.arrow σ τ) (.all σ (A.subst
        (substCons (.app (.var (.vs .vz)) (.var .vz))
          (substCons (.var .vz) ⟨fun v ↦ .var (.vs (.vs v))⟩))))))
  | ip_univ {Γ σ} {A : HAOmegaFormula Γ} (hU : A.isUniversal = true)
      (B : HAOmegaFormula (σ :: Γ)) (h : c = false) :
      OmegaProvable c Γ (.imp (.imp A (.ex σ B)) (.ex σ (.imp A.weaken B)))
  | mp_omega {Γ σ} {A : HAOmegaFormula (σ :: Γ)} (hQF : A.isQF = true) (h : c = false) :
      OmegaProvable c Γ (.imp (.neg (.neg (.ex σ A))) (.ex σ A))
  | dne {Γ} (A : HAOmegaFormula Γ) (h : c = true) : OmegaProvable c Γ (.imp (.neg (.neg A)) A)
/-- Provability in intuitionistic `WE-HA^ω + AC + IP_∀ + MP^ω`. -/
@[reducible, expose] def HAOmegaProvable := OmegaProvable false
/-- Provability in classical `WE-PA^ω`. -/
@[reducible, expose] def PAOmegaProvable := OmegaProvable true
private abbrev HA := HAOmegaProvable
section
variable {Γ Δ Θ : List SystemTType} {σ τ : SystemTType}
private theorem mk_imp_r {A B : Fm Γ} (U : Tm (dP A :: Γ) (dP B))
    (Y : Tm (dN B :: dP A :: Γ) (dN A))
    (h : ∀ (ρ : Env Γ) (a : (dP A).eval) (v : (dN B).eval),
      (dM A).eval (eC (Y.eval (eC v (eC a ρ))) (eC a ρ)) →
      (dM B).eval (eC v (eC (U.eval (eC a ρ)) ρ))) :
    ∃ t : Tm Γ (dP (.imp A B)), ∀ ρ y, (dM (.imp A B)).eval (eC y (eC (t.eval ρ) ρ)) :=
  ⟨pT (.lam U) (.lam (.lam Y)), fun ρ y ↦ by simpa [dM_imp] using h ρ _ _⟩
private theorem mk_univ_r {A : Fm Γ} (hU : A.isUniversal = true) (h : ∀ ρ, A.eval ρ) :
    ∃ t : Tm Γ (dP A), ∀ ρ y, (dM A).eval (eC y (eC (t.eval ρ) ρ)) :=
  ⟨uDP A, fun ρ y ↦ (univDial_sound A hU ρ).1 (h ρ) y⟩
private theorem imp_mp {A B : Fm Γ} {t : Tm Γ (dP (.imp A B))}
    (ht : ∀ ρ y, (dM (.imp A B)).eval (eC y (eC (t.eval ρ) ρ))) (ρ : Env Γ) (a : (dP A).eval)
    (v : (dN B).eval) : (dM A).eval (eC (sV (t.eval ρ) a v) (eC a ρ)) →
      (dM B).eval (eC v (eC (fV (t.eval ρ) a) ρ)) := by simpa [dM_imp] using ht ρ (pV a v)
/-- Soundness of Gödel's Dialectica interpretation for `WE-HA^ω + AC + IP_∀ + MP^ω` in `Γ`. -/
theorem dialecticaTranslation_haOmega_soundness_ctx {A : HAOmegaFormula Γ}
    (h : HAOmegaProvable Γ A) : ∃ t : GodelSystemTTerm Γ (dialPosType A),
      ∀ (ρ : SystemTEnv Γ) (y : (dialNegType A).eval),
        (dialMatrix A).eval (envCons y (envCons (t.eval ρ) ρ)) := by
  induction h with
  | imp_id _ => exact mk_imp_r v0 v0 fun _ _ _ h ↦ h
  | dne _ h => exact absurd h (by decide)
  | exfalso _ => exact mk_imp_r (defaultTerm _) .zero fun _ _ _ h ↦ False.elim h
  | eq_refl _ => exact ⟨.zero, fun ρ _ ↦ (dM_eq ..).mpr rfl⟩
  | zero_ne_succ n => exact mk_univ_r rfl fun ρ h ↦ Nat.zero_ne_add_one (n.eval ρ) h
  | succ_inj _ _ => exact mk_univ_r rfl fun _ h ↦ Nat.succ.inj h
  | step_eq hs => exact mk_univ_r (isUniversal_extEq _ _ _) fun ρ ↦
      (eval_extEq_iff ..).mpr (GodelSystemTTerm.eval_of_step hs ρ)
  | syl _ _ ih1 ih2 =>
      let ⟨t1, ht1⟩ := ih1; let ⟨t2, ht2⟩ := ih2
      exact mk_imp_r (.app (fT t2.weaken) (.app (fT t1.weaken) v0))
        (.app (.app (sT t1.weaken.weaken) v1)
          (.app (.app (sT t2.weaken.weaken) (.app (fT t1.weaken.weaken) v1)) v0))
        fun ρ a w hA ↦ by simpa using imp_mp ht2 ρ _ w (imp_mp ht1 ρ a _ (by simpa using hA))
  | mp _ _ ihF ihA =>
      let ⟨tF, htF⟩ := ihF; let ⟨tA, htA⟩ := ihA
      exact ⟨.app (fT tF) tA, fun ρ v ↦ by simpa using imp_mp htF ρ _ v (htA ρ _)⟩
  | export_ _ ih =>
      let ⟨t, ht⟩ := ih
      exact mk_imp_r (pT (.lam (.app (fT t.weaken.weaken) (pT v1 v0)))
          (.lam (.lam (sT (.app (.app (sT t.weaken.weaken.weaken) (pT v2 v1)) v0)))))
        (fT (.app (.app (sT t.weaken.weaken) (pT v1 (fT v0))) (sT v0)))
        fun ρ a y hA ↦ (dM_imp ..).mpr fun hB ↦ by
          simpa using imp_mp ht ρ (pV a (fV y)) (sV y)
            ((dM_and ..).mpr ⟨by simpa using hA, by simpa using hB⟩)
  | import_ _ ih =>
      let ⟨t, ht⟩ := ih
      exact mk_imp_r (.app (fT (.app (fT t.weaken) (fT v0))) (sT v0))
        (pT (.app (.app (sT t.weaken.weaken) (fT v1)) (pT (sT v1) v0))
          (.app (.app (sT (.app (fT t.weaken.weaken) (fT v1))) (sT v1)) v0)) fun ρ p w hAB ↦ by
        have h := (dM_and ..).mp hAB; simpa using (dM_imp ..).mp
          (imp_mp ht ρ (fV p) (pV (sV p) w) (by simpa using h.1)) (by simpa using h.2)
  | and_elim_l _ _ =>
      exact mk_imp_r (fT v0) (pT v0 (defaultTerm _))
        fun _ _ _ h ↦ by simpa using ((dM_and ..).mp h).1
  | and_elim_r _ _ =>
      exact mk_imp_r (sT v0) (pT (defaultTerm _) v0)
        fun _ _ _ h ↦ by simpa using ((dM_and ..).mp h).2
  | @and_intro Γ A B C _ _ ih1 ih2 =>
      let ⟨t1, ht1⟩ := ih1; let ⟨t2, ht2⟩ := ih2; let Γ₁ := prodType (dN A) (dN B) :: dP C :: Γ
      let y1 : Tm Γ₁ _ := .app (.app (sT t1.weaken.weaken) v1) (fT v0)
      let y2 : Tm Γ₁ _ := .app (.app (sT t2.weaken.weaken) v1) (sT v0)
      let test := (qfCharTerm (dM C)).subst (substCons y1 (substCons v1 drop2))
      refine mk_imp_r (pT (.app (fT t1.weaken) v0) (.app (fT t2.weaken) v0))
        (.app (.app (.app ifZeroTerm test) y2) y1) fun ρ c y hC ↦ (dM_and ..).mpr ?_
      let z1 := sV (t1.eval ρ) c (fV y)
      have hq := qfCharTerm_eq_zero_iff (isQF_dialMatrix C) (eC z1 (eC c ρ))
      have hC' : (dM C).eval (eC (if (qfCharTerm (dM C)).eval (eC z1 (eC c ρ)) = 0 then
          sV (t2.eval ρ) c (sV y) else z1) (eC c ρ)) := by
        simpa [test, y1, y2, z1, GodelSystemTTerm.eval_subst] using hC
      by_cases ht : (dM C).eval (eC z1 (eC c ρ))
      · rw [hq.mpr ht, ite_eq_left_iff.mpr fun hn ↦ False.elim (hn rfl)] at hC'
        simpa using And.intro (imp_mp ht1 ρ c (fV y) ht) (imp_mp ht2 ρ c (sV y) hC')
      · rw [ite_eq_right_iff.mpr fun h0 ↦ False.elim (ht (hq.mp h0))] at hC'; exact absurd hC' ht
  | or_intro_l _ _ =>
      exact mk_imp_r (pT .zero (pT v0 (defaultTerm _))) (fT v0) fun _ _ _ h ↦
        (dM_or ..).mpr ⟨fun _ ↦ by simpa using h, fun hne ↦ False.elim (hne (by simp))⟩
  | or_intro_r _ _ =>
      exact mk_imp_r (pT (.succ .zero) (pT (defaultTerm _) v0)) (sT v0) fun _ _ _ h ↦
        (dM_or ..).mpr ⟨fun h0 ↦ by simp at h0, fun _ ↦ by simpa using h⟩
  | or_elim _ _ ihA ihB =>
      let ⟨tA, htA⟩ := ihA; let ⟨tB, htB⟩ := ihB
      refine mk_imp_r (.app (.app (.app ifZeroTerm (fT v0)) (.app (fT tA.weaken) (fT (sT v0))))
          (.app (fT tB.weaken) (sT (sT v0))))
        (pT (.app (.app (sT tA.weaken.weaken) (fT (sT v1))) v0)
          (.app (.app (sT tB.weaken.weaken) (sT (sT v1))) v0)) fun ρ p w hP ↦ ?_
      have h := (dM_or ..).mp hP; simp only [GodelSystemTTerm.eval, eval_ifZeroTerm, eval_fstTerm,
        eval_sndTerm, envCons_vz, eval_weaken]; split_ifs with hk
      · exact imp_mp htA ρ _ w (by simpa using h.1 hk)
      · exact imp_mp htB ρ _ w (by simpa using h.2 hk)
  | all_elim A u =>
      exact mk_imp_r (castTerm (dP_s _ A).symm (.app v0 u.weaken))
        (pT u.weaken.weaken (castTerm (dN_s _ A) v0)) fun ρ f v h ↦
        (dM_subst0 A u ρ v _).mpr (by simpa using (dM_all ..).mp h)
  | @all_intro_imp Γ σ B A _ ih =>
      let ⟨t, ht⟩ := ih; let t_in : Tm (σ :: dP B :: Γ) _ := t.rename (renLift renShift)
      let t_y : Tm (prodType σ (dN A) :: dP B :: Γ) _ := t.subst (substCons (fT v0) drop2)
      refine mk_imp_r (.lam (.app (fT t_in) (castTerm (dP_s _ B).symm v1)))
        (castTerm (dN_s _ B) (.app (.app (sT t_y) (castTerm (dP_s _ B).symm v1)) (sT v0)))
        fun ρ b y hB ↦ (dM_all ..).mpr ?_
      have htr : t_in.eval (eC (fV y) (eC b ρ)) = t.eval (eC (fV y) ρ) := by
        simp only [t_in, eval_rename]; exact congrArg t.eval (by ext _ v; cases v <;> rfl)
      simpa [htr] using imp_mp ht (eC (fV y) ρ) (castVal (dP_s _ B).symm b) (sV y)
        ((dM_weaken B (fV y) ρ _ _).mpr (by simpa [t_y, GodelSystemTTerm.eval_subst] using hB))
  | ex_intro A u =>
      exact mk_imp_r (pT u.weaken (castTerm (dP_s _ A) v0)) (castTerm (dN_s _ A).symm v0)
        fun ρ x v h ↦ (dM_ex ..).mpr (by simpa using (dM_subst0 A u ρ _ x).mp h)
  | @ex_elim_imp Γ σ A B _ ih =>
      let ⟨t, ht⟩ := ih
      let t_u : Tm (prodType σ (dP A) :: Γ) _ := t.subst (substCons (fT v0) (substOfRen renShift))
      let t_y : Tm (dN B :: prodType σ (dP A) :: Γ) _ := t.subst (substCons (fT v1) drop2)
      refine mk_imp_r (castTerm (dP_s _ B) (.app (fT t_u) (sT v0)))
        (.app (.app (sT t_y) (sT v1)) (castTerm (dN_s _ B).symm v0)) fun ρ p v hA ↦ ?_
      have htu : t_u.eval (eC p ρ) = t.eval (eC (fV p) ρ) := by
        simp only [t_u, GodelSystemTTerm.eval_subst]; exact congrArg t.eval
          (by ext _ w; cases w <;> simp [evalSubst, substCons, substOfRen, renShift, eC])
      simpa [htu] using (dM_weaken B (fV p) ρ _ _).mp (imp_mp ht (eC (fV p) ρ) (sV p)
        (castVal (dN_s _ B).symm v) (by
          simpa [t_y, GodelSystemTTerm.eval_subst] using (dM_ex ..).mp hA))
  | eq_subst A s t =>
      have hP := (dP_s (substCons s substId) A).trans (dP_s (substCons t substId) A).symm
      have hN := (dN_s (substCons t substId) A).trans (dN_s (substCons s substId) A).symm
      refine mk_imp_r (pT (.lam (castTerm hP v0)) (.lam (.lam (castTerm hN v0)))) .zero
        fun ρ _ y hEq ↦ (dM_imp ..).mpr fun hAs ↦ ?_
      have h1 := (dM_subst0 A s ρ _ (fV y)).mp (by simpa using hAs)
      exact (dM_subst0 A t ρ (sV y) _).mpr (by simpa [castVal_trans, ← (dM_eq ..).mp hEq] using h1)
  | weak_ext hQF _ _ ih =>
      let ⟨t, ht⟩ := ih
      refine mk_univ_r (by simpa [HAOmegaFormula.isUniversal, HAOmegaFormula.isQF]) fun ρ hA ↦ ?_
      have hExt := (univDial_sound _ (isUniversal_extEq _ _ _) ρ).2.1 _ fun v ↦
        imp_mp ht ρ ((uDP _).eval ρ) v ((qfDial_sound _ hQF ρ).1 hA _)
      simp only [HAOmegaFormula.eval, GodelSystemTTerm.eval_subst0, (eval_extEq_iff ..).mp hExt]
  | @ind Γ A _ _ ih0 ihs =>
      let ⟨t0, ht0⟩ := ih0; let ⟨ts, hts⟩ := ihs; let x0 : Tm Γ (dP A) := castTerm (dP_s _ A) t0
      let θs : Sub (.nat :: Γ) (.nat :: Γ) := substCons (.succ v0) (substOfRen renShift)
      let st : Tm Γ _ := .lam (.lam (castTerm (dP_s θs A) (.app (fT ts.weaken) v0)))
      refine ⟨.lam (.recursor x0.weaken st.weaken v0), fun ρ y ↦ (dM_all ..).mpr ?_⟩
      suffices ∀ n (w : (dN A).eval), (dM A).eval (eC w
        (eC (Nat.rec (x0.eval ρ) (st.eval ρ) n) (eC n ρ))) by simpa using this (fV y) (sV y)
      intro n; induction n with
      | zero => exact fun w ↦ by simpa [x0, castVal_trans] using
          (dM_subst0 A .zero ρ (castVal (dN_s _ A).symm w) (t0.eval ρ)).mp (ht0 ρ _)
      | succ k ihk =>
          intro w; have hθ : evalSubst θs (eC k ρ) = eC (k + 1) ρ := by ext _ v; cases v <;> rfl
          simpa [st, hθ, castVal_trans] using (dM_subst A θs (eC k ρ)
            (castVal (dN_s θs A).symm w) _).mp (imp_mp hts (eC k ρ) _ _ (ihk _))
  | @ac Γ σ τ A _ =>
      let θac : Sub _ (σ :: .arrow σ τ :: Γ) := substCons (.app v1 v0) (substCons v0 drop2)
      refine mk_imp_r (pT (.lam (fT (.app v1 v0)))
          (.lam (castTerm (dP_s θac A).symm (sT (.app v1 v0)))))
        (pT (fT v0) (castTerm (dN_s θac A) (sT v0)))
        fun ρ F y h ↦ (dM_ex ..).mpr ((dM_all ..).mpr ?_)
      simp only [eval_pairTerm, fstVal_pairVal, sndVal_pairVal, GodelSystemTTerm.eval,
        eval_fstTerm, eval_sndTerm, eval_castTerm, envCons_vz, envCons_vs]
      exact (dM_subst A θac (eC (fV y) (eC (fun a ↦ fV (F a)) ρ)) (sV y)
        (castVal (dP_s θac A).symm (sV (F (fV y))))).mpr
        (by simpa [θac] using (dM_ex A ..).mp ((dM_all (.ex τ A) ..).mp h))
  | @ip_univ Γ σ A hU B _ =>
      let u0 : Tm (dP (.imp A (.ex σ B)) :: Γ) _ := .app (fT v0) (uDP A).weaken
      let fix : Tm (dN B :: dP (A.weaken (σ := σ)) :: dP (.imp A (.ex σ B)) :: Γ) (dN A) :=
        (uFN A).subst (substCons (.app (.app (sT v2) (uDP A).weaken.weaken.weaken) v0) drop3)
      refine mk_imp_r (pT (fT u0)
          (pT (.lam (sT u0).weaken) (.lam (.lam (castTerm (dN_s _ A).symm fix)))))
        (pT (uDP A).weaken.weaken (sT v0))
        fun ρ xL vR hL ↦ (dM_ex ..).mpr ((dM_imp ..).mpr fun hAw ↦ ?_)
      have hren := (dM_weaken A (fV (fV xL ((uDP A).eval ρ))) ρ
        (castVal (dN_s _ A).symm ((uFN A).eval (eC (sV xL ((uDP A).eval ρ) (sV vR)) ρ))) (fV vR)).mp
        (by simpa [u0, fix, GodelSystemTTerm.eval_subst] using hAw)
      simpa [u0] using (dM_ex ..).mp ((dM_imp ..).mp hL
        (by simpa using (univDial_sound A hU ρ).2.2 _ _ (by simpa using hren)))
  | @mp_omega Γ σ A hQF _ =>
      let zT : Tm (dP (.imp (.imp (.ex σ A) .bot) .bot) :: Γ) (dP (.imp (.ex σ A) .bot)) :=
        pT (.lam .zero) (.lam (.lam ((qDN A).subst (substCons (fT v1) drop3))))
      let aT := fT (fT (.app (.app (sT v0) zT) .zero))
      refine mk_imp_r (pT aT ((uDP A).subst (substCons aT (substOfRen renShift))))
        (pT zT.weaken .zero) fun ρ xL v hL ↦ (dM_ex ..).mpr ?_
      let e0 := fV (sV xL (zT.eval (eC xL ρ)) 0)
      have hL' : (dM A).eval (eC ((qDN A).eval (eC (fV e0) ρ)) (eC (sV e0) (eC (fV e0) ρ))) := by
        by_contra hna; exact (dM_imp ..).mp hL ((dM_imp ..).mpr fun h1 ↦
          hna (by simpa [e0, zT, GodelSystemTTerm.eval_subst] using (dM_ex ..).mp h1))
      simpa [aT, e0, GodelSystemTTerm.eval_subst, renShift] using
        (qfDial_sound A hQF (eC (fV e0) ρ)).1 ((qfDial_sound A hQF (eC (fV e0) ρ)).2 (sV e0) hL') v
/-- **Gödel's Dialectica Soundness Theorem** for closed formulas of `WE-HA^ω + AC + IP_∀ + MP^ω`. -/
theorem dialecticaTranslation_haOmega_soundness {A : HAOmegaFormula []} (h : HAOmegaProvable [] A) :
    ∃ t : GodelSystemTTerm [] (dialPosType A), ∀ y : (dialNegType A).eval,
      (dialMatrix A).eval (envCons y (envCons (t.eval emptyTEnv) emptyTEnv)) :=
  let ⟨t, ht⟩ := dialecticaTranslation_haOmega_soundness_ctx h; ⟨t, ht emptyTEnv⟩
/-- **`Π^0_2` Witness Extraction for `WE-HA^ω + AC + IP_∀ + MP^ω`**. -/
theorem dialectica_pi02_extraction {A : HAOmegaFormula [.nat, .nat]} (hQF : A.isQF = true)
    (h : HAOmegaProvable [] (.all .nat (.ex .nat A))) :
    ∃ t : GodelSystemTTerm [] (.arrow .nat .nat),
      ∀ n : ℕ, A.eval (envCons (t.eval emptyTEnv n) (envCons n emptyTEnv)) := by
  obtain ⟨w, hw⟩ := dialecticaTranslation_haOmega_soundness h
  refine ⟨.lam (fT (.app w.weaken v0)), fun n ↦ ?_⟩; let m := fV (w.eval emptyTEnv n)
  have hm := hw (pV n ((qDN A).eval (eC m (eC n emptyTEnv)))); rw [dM_all, dM_ex] at hm
  simpa [m] using (qfDial_sound A hQF (eC m (eC n emptyTEnv))).2 _ (by simpa [m] using hm)
/-! ### Gödel–Gentzen Negative Translation and `PA^ω` `Π^0_2` Extraction -/
/-- Gödel–Gentzen negative translation embedding `WE-PA^ω` into `WE-HA^ω + MP^ω`. -/
@[expose] def negTrans : {Γ : List SystemTType} → HAOmegaFormula Γ → HAOmegaFormula Γ
  | _, .eq s t => .eq s t | _, .bot => .bot | _, .and A B => .and (negTrans A) (negTrans B)
  | _, .or A B => .neg (.and (.neg (negTrans A)) (.neg (negTrans B)))
  | _, .imp A B => .imp (negTrans A) (negTrans B)
  | _, .all σ A => .all σ (negTrans A) | _, .ex σ A => .neg (.all σ (.neg (negTrans A)))
private theorem negTrans_subst (θ : Sub Γ Δ) (A : Fm Γ) :
    negTrans (A.subst θ) = (negTrans A).subst θ := by
  induction A generalizing Δ <;> simp_all [negTrans, HAOmegaFormula.subst, HAOmegaFormula.neg]
private theorem ha_sub_comp (η : Sub Δ Θ) (θ : Sub Γ Δ) (A : Fm Γ) :
    (A.subst θ).subst η = A.subst (substComp η θ) := by
  induction A generalizing Δ Θ <;> simp_all [HAOmegaFormula.subst, subst_comp, substLift_substComp]
private theorem ha_sub_id (A : Fm Γ) : A.subst substId = A := by
  induction A <;> simp_all [HAOmegaFormula.subst, substLift_id]
private theorem ha_sub0_lv (A : Fm (σ :: Γ)) : (A.rename (renLift renShift)).subst0 v0 = A := by
  dsimp only [HAOmegaFormula.rename, HAOmegaFormula.subst0]
  rw [ha_sub_comp, show substComp (substCons v0 substId) (substOfRen (renLift renShift)) = substId
    from by ext _ v; cases v <;> rfl, ha_sub_id]
private theorem ha_impE {D A B : Fm Γ} (h1 : HA Γ (.imp D (.imp A B))) (h2 : HA Γ (.imp D A)) :
    HA Γ (.imp D B) := .syl (.and_intro (.imp_id D) h2) (.import_ h1)
private theorem ha_cp {A B : Fm Γ} (h : HA Γ (.imp A B)) : HA Γ (.imp (.neg B) (.neg A)) :=
  .export_ (ha_impE (.and_elim_l _ _) (.syl (.and_elim_r _ _) h))
private theorem ha_or_l {A B : Fm Γ} : HA Γ (.imp A (.neg (.and (.neg A) (.neg B)))) :=
  .export_ (ha_impE (.syl (.and_elim_r _ _) (.and_elim_l _ _)) (.and_elim_l _ _))
private theorem ha_or_r {A B : Fm Γ} : HA Γ (.imp B (.neg (.and (.neg A) (.neg B)))) :=
  .export_ (ha_impE (.syl (.and_elim_r _ _) (.and_elim_r _ _)) (.and_elim_l _ _))
private theorem ha_or_e {A B C : Fm Γ} (hA : HA Γ (.imp A C)) (hB : HA Γ (.imp B C)) :
    HA Γ (.imp (.neg (.and (.neg A) (.neg B))) (.neg (.neg C))) :=
  .export_ (ha_impE (.and_elim_l _ _) (.and_intro (.syl (.and_elim_r _ _) (ha_cp hA))
    (.syl (.and_elim_r _ _) (ha_cp hB))))
private theorem ha_all_w (A : Fm (σ :: Γ)) :
    HA (σ :: Γ) (.imp (HAOmegaFormula.all σ A).weaken A) := by
  simpa [HAOmegaFormula.weaken, HAOmegaFormula.rename, HAOmegaFormula.subst, substLift_of_ren,
    ha_sub0_lv] using OmegaProvable.all_elim (c := false) (A.rename (renLift renShift)) v0
private theorem ha_dne_qf {A : Fm Γ} (hQF : A.isQF = true) : HA Γ (.imp (.neg (.neg A)) A) :=
  .syl (ha_cp (ha_cp (by
    have hw : (A.weaken (σ := .nat)).subst0 .zero = A := by
      dsimp only [HAOmegaFormula.weaken, HAOmegaFormula.rename, HAOmegaFormula.subst0]
      rw [ha_sub_comp, show substComp (substCons .zero substId) (substOfRen renShift) = substId
        from by ext _ _; rfl, ha_sub_id]
    simpa [hw] using OmegaProvable.ex_intro (c := false) (A.weaken (σ := .nat)) .zero)))
    (.syl (.mp_omega (by rw [isQs]; exact hQF) rfl) (.ex_elim_imp (.imp_id _)))
private theorem ha_dne_nt (A : Fm Γ) : HA Γ (.imp (.neg (.neg (negTrans A))) (negTrans A)) := by
  induction A with
  | eq _ _ => exact ha_dne_qf rfl | bot => exact ha_impE (.imp_id _) (.export_ (.and_elim_r _ _))
  | and _ _ ihA ihB =>
      exact .and_intro (.syl (ha_cp (ha_cp (.and_elim_l _ _))) ihA)
        (.syl (ha_cp (ha_cp (.and_elim_r _ _))) ihB)
  | or _ _ | ex _ _ =>
      exact .export_ (ha_impE (.and_elim_l _ _)
        (.export_ (ha_impE (.and_elim_r _ _) (.syl (.and_elim_l _ _) (.and_elim_r _ _)))))
  | imp A B _ ihB =>
      let C := HAOmegaFormula.and (.and (.neg (.neg (.imp (negTrans A) (negTrans B)))) (negTrans A))
        (.neg (negTrans B))
      exact .export_ (.syl (.export_ (ha_impE (D := C) (.syl (.and_elim_l _ _) (.and_elim_l _ _))
        (.export_ (ha_impE (.syl (.and_elim_l _ _) (.and_elim_r _ _)) (ha_impE (.and_elim_r _ _)
          (.syl (.and_elim_l _ _) (.syl (.and_elim_l _ _) (.and_elim_r _ _)))))))) ihB)
  | all _ A ih => exact .all_intro_imp (.syl (ha_cp (ha_cp (ha_all_w (negTrans A)))) ih)
private theorem ha_nt_qf {A : Fm Γ} (hQF : A.isQF = true) :
    HA Γ (.imp A (negTrans A)) ∧ HA Γ (.imp (negTrans A) A) := by
  induction A with
  | eq _ _ | bot => exact ⟨.imp_id _, .imp_id _⟩
  | and _ _ ihA ihB => rw [HAOmegaFormula.isQF, Bool.and_eq_true] at hQF
                       obtain ⟨a1, a2⟩ := ihA hQF.1; obtain ⟨b1, b2⟩ := ihB hQF.2
                       exact ⟨.and_intro (.syl (.and_elim_l _ _) a1) (.syl (.and_elim_r _ _) b1),
                         .and_intro (.syl (.and_elim_l _ _) a2) (.syl (.and_elim_r _ _) b2)⟩
  | or A B ihA ihB => rw [HAOmegaFormula.isQF, Bool.and_eq_true] at hQF
                      obtain ⟨a1, a2⟩ := ihA hQF.1; obtain ⟨b1, b2⟩ := ihB hQF.2
                      exact ⟨.or_elim (.syl a1 ha_or_l) (.syl b1 ha_or_r),
                        .syl (ha_or_e (.syl a2 (.or_intro_l A B)) (.syl b2 (.or_intro_r A B)))
                          (ha_dne_qf (by simp [HAOmegaFormula.isQF, hQF]))⟩
  | imp _ _ ihA ihB => rw [HAOmegaFormula.isQF, Bool.and_eq_true] at hQF
                       obtain ⟨a1, a2⟩ := ihA hQF.1; obtain ⟨b1, b2⟩ := ihB hQF.2
                       exact ⟨.export_ (.syl (ha_impE (.and_elim_l _ _) (.syl (.and_elim_r _ _) a2))
                           b1), .export_ (.syl (ha_impE (.and_elim_l _ _)
                           (.syl (.and_elim_r _ _) a1)) b2)⟩
  | all _ _ | ex _ _ => simp [HAOmegaFormula.isQF] at hQF
end
private theorem negTrans_extEq {Γ} (σ : Ty) (s t : Tm Γ σ) :
    negTrans (extEq σ s t) = extEq σ s t := by
  induction σ generalizing Γ with | nat => rfl | arrow _ _ _ ih => exact congrArg _ (ih _ _)
/-- **Gödel–Gentzen Negative Translation Soundness**: `WE-PA^ω` embeds into `WE-HA^ω + MP^ω`. -/
theorem negTrans_sound {Γ} {A : HAOmegaFormula Γ} (h : PAOmegaProvable Γ A) :
    HAOmegaProvable Γ (negTrans A) := by
  induction h with
  | imp_id _ => exact .imp_id _ | exfalso _ => exact .exfalso _ | eq_refl _ => exact .eq_refl _
  | syl _ _ h1 h2 => exact .syl h1 h2 | mp _ _ h1 h2 => exact .mp h1 h2
  | export_ _ ih => exact .export_ ih | import_ _ ih => exact .import_ ih
  | and_elim_l _ _ => exact .and_elim_l _ _ | and_elim_r _ _ => exact .and_elim_r _ _
  | and_intro _ _ h1 h2 => exact .and_intro h1 h2 | or_intro_l _ _ => exact ha_or_l
  | or_intro_r _ _ => exact ha_or_r | or_elim _ _ hA hB => exact .syl (ha_or_e hA hB) (ha_dne_nt _)
  | dne A _ => exact ha_dne_nt A | zero_ne_succ _ => exact .zero_ne_succ _
  | succ_inj _ _ => exact .succ_inj _ _ | step_eq hs => rw [negTrans_extEq]; exact .step_eq hs
  | all_elim A u =>
      simpa [negTrans, negTrans_subst] using OmegaProvable.all_elim (c := false) (negTrans A) u
  | all_intro_imp _ ih => exact .all_intro_imp (by simpa [negTrans, negTrans_subst] using ih)
  | ex_intro A u =>
      exact .export_ (ha_impE (.syl (.and_elim_r _ _) (by
        simpa [HAOmegaFormula.subst, HAOmegaFormula.neg, negTrans_subst] using
          OmegaProvable.all_elim (c := false) (.neg (negTrans A)) u)) (.and_elim_l _ _))
  | @ex_elim_imp Γ σ A B _ ih =>
      refine .syl (ha_cp (.all_intro_imp ?_)) (ha_dne_nt B)
      simpa [negTrans, HAOmegaFormula.weaken, HAOmegaFormula.rename, HAOmegaFormula.subst,
        HAOmegaFormula.neg, negTrans_subst] using ha_cp ih
  | eq_subst A s t =>
      simpa [negTrans, negTrans_subst] using OmegaProvable.eq_subst (c := false) (negTrans A) s t
  | weak_ext hQF r _ ih =>
      rw [negTrans, negTrans_extEq] at ih
      exact .syl (ha_nt_qf hQF).2 (.weak_ext hQF r (.syl (ha_nt_qf hQF).1 ih))
  | ind A _ _ ih0 ihs =>
      exact .ind (negTrans A) (by simpa [negTrans_subst] using ih0)
        (by simpa [negTrans, negTrans_subst] using ihs)
  | ac _ h | ip_univ _ _ h | mp_omega _ h => exact absurd h (by decide)
/-- **`Π^0_2` Witness Extraction for Classical `WE-PA^ω`**. -/
theorem paOmega_pi02_extraction {A : HAOmegaFormula [.nat, .nat]} (hQF : A.isQF = true)
    (h : PAOmegaProvable [] (.all .nat (.ex .nat A))) :
    ∃ t : GodelSystemTTerm [] (.arrow .nat .nat),
      ∀ n : ℕ, A.eval (envCons (t.eval emptyTEnv n) (envCons n emptyTEnv)) :=
  dialectica_pi02_extraction hQF (.mp (.all_intro_imp (.syl (ha_all_w _) (.syl (ha_cp
    (OmegaProvable.all_intro_imp (B := .neg (.ex .nat A)) (ha_cp (.syl (ha_nt_qf hQF).2 (by
      simpa [HAOmegaFormula.weaken, HAOmegaFormula.rename, HAOmegaFormula.subst, substLift_of_ren,
        ha_sub0_lv] using OmegaProvable.ex_intro (c := false) (A.rename (renLift renShift)) v0)))))
    (.mp_omega hQF rfl)))) (negTrans_sound h))
/-! ## Section 4: Howard–Bezem Strong Hereditary Majorizability and Uniform Fan Bounding -/
/-- Strong hereditary majorizability `x ≤* y`. -/ def StrongMaj :
    (σ : SystemTType) → σ.eval → σ.eval → Prop
  | .nat, x, y => x ≤ y
  | .arrow α β, f, g => ∀ u v, StrongMaj α u v → StrongMaj β (f u) (g v) ∧ StrongMaj β (g u) (g v)
private abbrev SM := @StrongMaj
/-- Pointwise maximum combinator in System `T`. -/ def maxTypeTerm {Γ} :
    (σ : SystemTType) → GodelSystemTTerm Γ (.arrow σ (.arrow σ σ))
  | .nat => maxNatTerm
  | .arrow _ β => .lam (.lam (.lam (.app (.app (maxTypeTerm β) (.app v2 v0)) (.app v1 v0))))
/-- Howard's syntactic majorant translation. -/ def majorant :
    {Γ : List SystemTType} → {σ : SystemTType} → GodelSystemTTerm Γ σ → GodelSystemTTerm Γ σ
  | _, _, .var v => .var v | _, _, .zero => .zero | _, _, .succ n => .succ (majorant n)
  | _, σ, .recursor z s n => .recursor (majorant z) (.lam (.lam (.app (.app (maxTypeTerm σ)
      (.app (.app (majorant s).weaken.weaken v1) v0)) v0))) (majorant n)
  | _, _, .lam b => .lam (majorant b) | _, _, .app f u => .app (majorant f) (majorant u)
section
variable {Γ : List SystemTType} {σ α β : SystemTType}
@[simp] theorem strongMaj_nat_iff (x y : ℕ) : StrongMaj .nat x y ↔ x ≤ y := Iff.rfl
theorem strongMaj_arrow_iff (f g : (SystemTType.arrow α β).eval) :
    StrongMaj (.arrow α β) f g ↔
      ∀ u v, StrongMaj α u v → StrongMaj β (f u) (g v) ∧ StrongMaj β (g u) (g v) := Iff.rfl
/-- Strong majorants self-majorize (`x ≤* y → y ≤* y`). -/ theorem StrongMaj.self_right
    {x y : σ.eval} (h : StrongMaj σ x y) : StrongMaj σ y y := by
  cases σ with
  | nat => exact le_refl y | arrow _ _ => exact fun u v huv ↦ ⟨(h u v huv).2, (h u v huv).2⟩
/-- Transitivity of `StrongMaj`. -/ theorem StrongMaj.trans {x y z : σ.eval}
    (h₁ : StrongMaj σ x y) (h₂ : StrongMaj σ y z) : StrongMaj σ x z := by
  induction σ with
  | nat => exact le_trans h₁ h₂
  | arrow _ _ _ ih =>
      exact fun u v huv ↦ ⟨ih (h₁ u v huv).1 (h₂ v v huv.self_right).1, (h₂ u v huv).2⟩
/-- Application rule. -/ theorem StrongMaj.apply {f g : (SystemTType.arrow α β).eval}
    {u v : α.eval} (hf : StrongMaj (.arrow α β) f g) (hu : StrongMaj α u v) :
    StrongMaj β (f u) (g v) := (hf u v hu).1
/-- Monotonicity of self-majorizing functionals. -/ theorem StrongMaj.mono
    {g : (SystemTType.arrow α β).eval} (hg : StrongMaj (.arrow α β) g g) {u v : α.eval}
    (hu : StrongMaj α u v) : StrongMaj β (g u) (g v) := (hg u v hu).2
/-- Pointwise maximum at finite type `σ` (semantic). -/ @[expose] def maxVal :
    (σ : SystemTType) → σ.eval → σ.eval → σ.eval
  | .nat, x, y => max x y | .arrow _ β, f, g => fun u ↦ maxVal β (f u) (g u)
@[simp] theorem eval_maxTypeTerm (σ : SystemTType) (ρ : SystemTEnv Γ) (x y : σ.eval) :
    (maxTypeTerm (Γ := Γ) σ).eval ρ x y = maxVal σ x y := by
  induction σ generalizing Γ with
  | nat => exact eval_maxNatTerm ρ x y | arrow _ _ _ ih => funext u; simp [maxTypeTerm, maxVal, ih]
private theorem strongMaj_maxVal :
    (∀ {x₁ y₁ x₂ y₂ : σ.eval}, SM σ x₁ y₁ → SM σ x₂ y₂ → SM σ (maxVal σ x₁ x₂) (maxVal σ y₁ y₂)) ∧
    (∀ {x₁ y₁ y₂ : σ.eval}, SM σ x₁ y₁ → SM σ y₂ y₂ → SM σ x₁ (maxVal σ y₁ y₂)) ∧
    (∀ {y₁ x₂ y₂ : σ.eval}, SM σ y₁ y₁ → SM σ x₂ y₂ → SM σ x₂ (maxVal σ y₁ y₂)) := by
  induction σ with
  | nat => exact ⟨fun h1 h2 ↦ max_le_max h1 h2, fun h1 _ ↦ le_trans h1 (le_max_left _ _),
      fun _ h2 ↦ le_trans h2 (le_max_right _ _)⟩
  | arrow _ _ _ ih => exact ⟨fun h1 h2 u v huv ↦
        ⟨ih.1 (h1 u v huv).1 (h2 u v huv).1, ih.1 (h1 u v huv).2 (h2 u v huv).2⟩,
      fun h1 h2 u v huv ↦ ⟨ih.2.1 (h1 u v huv).1 (h2 v v huv.self_right).1,
        ih.1 (h1 u v huv).2 (h2 u v huv).2⟩,
      fun h1 h2 u v huv ↦ ⟨ih.2.2 (h1 v v huv.self_right).1 (h2 u v huv).1,
        ih.1 (h1 u v huv).2 (h2 u v huv).2⟩⟩
private def majRec (z : σ.eval) (s : ℕ → σ.eval → σ.eval) (k : ℕ) : σ.eval :=
  Nat.rec z (fun j a ↦ maxVal σ (s j a) a) k
private theorem maj_rec_mono {z : σ.eval} {s : ℕ → σ.eval → σ.eval} (hz : SM σ z z)
    (hs : SM (.arrow .nat (.arrow σ σ)) s s) :
    (∀ k, SM σ (majRec z s k) (majRec z s k)) ∧
    (∀ {k₁ k₂}, k₁ ≤ k₂ → SM σ (majRec z s k₁) (majRec z s k₂)) := by
  have hs0 : ∀ k, SM σ (majRec z s k) (majRec z s k) :=
    Nat.rec hz fun k ih ↦ strongMaj_maxVal.1 (((hs k k (le_refl k)).1 _ _ ih).1) ih
  refine ⟨hs0, fun {k₁ _} hle ↦ ?_⟩; induction hle with
  | refl => exact hs0 k₁
  | @step m _ ih =>
      exact ih.trans (strongMaj_maxVal.2.2 (((hs m m (le_refl m)).1 _ _ (hs0 m)).1) (hs0 m))
private theorem majorant_sound_ctx (t : Tm Γ σ) :
    ∀ {ρ₁ ρ₂ : Env Γ}, (∀ {τ} (v : SystemTVar Γ τ), SM τ (ρ₁ v) (ρ₂ v)) →
      SM σ (t.eval ρ₁) ((majorant t).eval ρ₂) ∧
      SM σ ((majorant t).eval ρ₁) ((majorant t).eval ρ₂) := by
  induction t with
  | var v => exact fun hρ ↦ ⟨hρ v, hρ v⟩ | zero => exact fun _ ↦ ⟨le_refl 0, le_refl 0⟩
  | succ _ ih => exact fun hρ ↦ ⟨Nat.add_le_add_right (ih hρ).1 1, Nat.add_le_add_right (ih hρ).2 1⟩
  | app _ _ ihf ihu => exact fun hρ ↦ ⟨(ihf hρ).1.apply (ihu hρ).1, (ihf hρ).2.apply (ihu hρ).2⟩
  | lam _ ih =>
      intro _ ρ₂ hρ
      have hρ₂ : ∀ {τ} (v : SystemTVar _ τ), SM τ (ρ₂ v) (ρ₂ v) := fun v ↦ (hρ v).self_right
      exact ⟨fun _ _ huv ↦ ⟨(ih fun {_} w ↦ match w with | .vz => huv | .vs w => hρ w).1,
          (ih fun {_} w ↦ match w with | .vz => huv | .vs w => hρ₂ w).2⟩,
        fun _ _ huv ↦ ⟨(ih fun {_} w ↦ match w with | .vz => huv | .vs w => hρ w).2,
          (ih fun {_} w ↦ match w with | .vz => huv | .vs w => hρ₂ w).2⟩⟩
  | @recursor Γ σ z s n ihz ihs ihn =>
      intro ρ₁ ρ₂ hρ; obtain ⟨hz1, hz2⟩ := ihz hρ; obtain ⟨hs1, hs2⟩ := ihs hρ
      obtain ⟨hn1, hn2⟩ := ihn hρ; have hm := maj_rec_mono hz1.self_right hs1.self_right
      let mz := (majorant z).eval; let ms := (majorant s).eval; let mn := (majorant n).eval
      have hr1 : ∀ k, SM σ (Nat.rec (z.eval ρ₁) (s.eval ρ₁) k) (majRec (mz ρ₂) (ms ρ₂) k) :=
        Nat.rec hz1 fun k ihk ↦ strongMaj_maxVal.2.1 (((hs1 k k (le_refl k)).1 _ _ ihk).1) (hm.1 k)
      have hr2 : ∀ k, SM σ (majRec (mz ρ₁) (ms ρ₁) k) (majRec (mz ρ₂) (ms ρ₂) k) :=
        Nat.rec hz2 fun k ihk ↦ strongMaj_maxVal.1 (((hs2 k k (le_refl k)).1 _ _ ihk).1) ihk
      have hse : ∀ ρ, (majorant (.recursor z s n)).eval ρ = majRec (mz ρ) (ms ρ) (mn ρ) :=
        fun ρ ↦ by simp [majorant, eval_maxTypeTerm, majRec, mz, ms, mn]
      rw [hse ρ₁, hse ρ₂]; exact ⟨(hr1 _).trans (hm.2 hn1), (hr2 _).trans (hm.2 hn2)⟩
/-- Running monotone envelope `B^M(n) = max_{k ≤ n} B(k)`. -/ @[expose] def monotoneEnvelope
    (B : ℕ → ℕ) : ℕ → ℕ | 0 => B 0 | n + 1 => max (monotoneEnvelope B n) (B (n + 1))
private theorem strongMaj_monotoneEnvelope {α B : ℕ → ℕ} (h : ∀ k, α k ≤ B k) :
    SM (.arrow .nat .nat) α (monotoneEnvelope B) := by
  have hle : ∀ n, B n ≤ monotoneEnvelope B n := fun | 0 => le_refl _ | _ + 1 => le_max_right _ _
  have hm : ∀ {m n}, m ≤ n → monotoneEnvelope B m ≤ monotoneEnvelope B n := fun hmn ↦ by
    induction hmn with | refl => exact le_refl _ | step _ ih => exact le_trans ih (le_max_left _ _)
  exact fun m _ hmn ↦ ⟨le_trans (h m) (le_trans (hle m) (hm hmn)), hm hmn⟩
/-- **Howard–Bezem Strong Hereditary Majorizability and Fan Bounding Theorem**. -/
theorem howardBezem_hereditaryMajorizability_fan :
    (∀ (σ : SystemTType) (t : GodelSystemTTerm [] σ),
      ∃ tStar : GodelSystemTTerm [] σ, StrongMaj σ (t.eval emptyTEnv) (tStar.eval emptyTEnv)) ∧
    (∀ {Φ Ψ : (SystemTType.arrow (.arrow .nat .nat) .nat).eval},
      StrongMaj (.arrow (.arrow .nat .nat) .nat) Φ Ψ →
      ∀ B : ℕ → ℕ, ∃ M : ℕ, ∀ α : ℕ → ℕ, (∀ k, α k ≤ B k) → Φ α ≤ M) ∧
    (∀ (t : GodelSystemTTerm [] (.arrow (.arrow .nat .nat) .nat)) (B : ℕ → ℕ),
      ∃ M : ℕ, ∀ α : ℕ → ℕ, (∀ k, α k ≤ B k) → t.eval emptyTEnv α ≤ M) :=
  ⟨fun _ t ↦ ⟨majorant t, (majorant_sound_ctx t (ρ₂ := emptyTEnv) (fun v ↦ nomatch v)).1⟩,
    fun hΦ _ ↦ ⟨_, fun _ hα ↦ (hΦ _ _ (strongMaj_monotoneEnvelope hα)).1⟩,
    fun t _ ↦ ⟨_, fun _ hα ↦ ((majorant_sound_ctx t (ρ₂ := emptyTEnv)
      (fun v ↦ nomatch v)).1 _ _ (strongMaj_monotoneEnvelope hα)).1⟩⟩
/-! ### Consistency and Non-Vacuity Witnesses -/
/-- Consistency of `WE-HA^ω + AC + IP_∀ + MP^ω`. -/ theorem haOmega_consistent :
    ¬ HAOmegaProvable [] .bot := fun h ↦
  let ⟨_, ht⟩ := dialecticaTranslation_haOmega_soundness h; ht 0
/-- Consistency of classical `WE-PA^ω`. -/ theorem paOmega_consistent :
    ¬ PAOmegaProvable [] .bot := fun h ↦ haOmega_consistent (negTrans_sound h)
/-- Concrete `Π^0_2` extraction witness (`∀ n, ∃ m, m = n`). -/
private theorem pi02_extraction_identity_witness :
    ∃ t : GodelSystemTTerm [] (.arrow .nat .nat), ∀ n : ℕ, t.eval emptyTEnv n = n :=
  dialectica_pi02_extraction (A := .eq v0 v1) rfl (.mp (.all_intro_imp
    (.mp (.export_ (.and_elim_l _ _)) (.mp (.ex_intro (.eq v0 v1) v0) (.eq_refl v0))))
    (.eq_refl .zero))
/-- Positive witness: `id ≤* id`. -/ theorem strongMaj_id_self :
    StrongMaj (.arrow .nat .nat) id id := fun _ _ h ↦ ⟨h, h⟩
/-- Negative witness: `¬ ((· + 1) ≤* id)`. -/ theorem not_strongMaj_succ_id :
    ¬ StrongMaj (.arrow .nat .nat) (· + 1) id := fun h ↦ Nat.not_succ_le_zero 0 (h 0 0 le_rfl).1
/-- Sharpness witness: non-monotone functions do not self-majorize. -/
theorem not_strongMaj_nonmonotone_self :
    ¬ StrongMaj (.arrow .nat .nat) (fun n ↦ 1 - n) (fun n ↦ 1 - n) := fun h ↦
  Nat.not_succ_le_zero 0 (h 0 1 (Nat.zero_le 1)).1
end
end PaperLib.Logic.Realizability.Dialectica
end
