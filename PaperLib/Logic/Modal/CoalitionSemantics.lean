module

public import PaperLib.Logic.ManyValued.KleeneThreeOperators
public import PaperLib.Logic.Modal.CoalitionDerived
public import PaperLib.Topology.TopologicalSpace.Semitopology.QuorumSets

/-!
# Semantics, Fixedpoint Theory, and Validity of Three-Valued Coalition Logic

This module formalizes the three-valued denotational semantics, Knaster–Tarski least fixedpoint
theory, derived-operator denotations, and validity/entailment relations of coalition modal
fixedpoint logic (`CoalitionLogic.Formula`) over `KleeneThreeChain`.

- Context valuation complete lattice (`CoalitionLogic.ctxCompleteLattice`) and pointwise lattice
  operations (`ctxSup`, `ctxInf`) without creating global order-instance diamonds.
- Totalized denotation `CoalitionLogic.Formula.denote` over context tuples `(n, p, O, val)` into
  `KleeneThreeChain`, together with constructor equations, closedness/substitution lemmas, and
  functoriality along signature homomorphisms (`denote_map`).
- Simultaneous monotonicity/antimonotonicity (`denote_substFVar_mono`, `denote_substFVar_anti`)
  and Knaster–Tarski least fixedpoint theorems (`denote_mu_le`, `le_denote_mu`, `denote_mu_unfold`).
- Exact denotational characterizations for all derived connectives, spatial/quorum modalities,
  temporal fixedpoints (`sometime`, `forever`, `foreverNaive`, `infinitely`, `finally`, `recent`,
  `urecent`, `mru`), affine/unique existence, and pointwise/correctness modalities.
- Validity judgements (`ValidIn`, `ValidAtPoint`, `ValidAtStage`, `ValidInVal`, `Valid`), theory
  entailment (`ModelsTheory`, `Entails`), extensional equivalence (`ExtEquiv`), semantic
  pointwiseness (`IsPointwiseAt`, `IsPointwiseIn`, `pointwiseDenote`), and synchronization
  (`IsSynchronousAt`).

## Main declarations

- `CoalitionLogic.ctxCompleteLattice`, `CoalitionLogic.ctxSup`, `CoalitionLogic.ctxInf`:
  pointwise complete lattice structure on `CtxValuation`.
- `CoalitionLogic.Formula.denote`, `CoalitionLogic.Formula.denote_map`,
  `CoalitionLogic.Formula.denote_substFVar_mono`, `CoalitionLogic.Formula.denote_substFVar_anti`,
  `CoalitionLogic.Formula.denote_mu_unfold`: core denotational semantics and fixedpoint API.
- `CoalitionLogic.Formula.ValidIn`, `CoalitionLogic.Formula.ValidAtPoint`,
  `CoalitionLogic.Formula.ValidAtStage`, `CoalitionLogic.Formula.ValidInVal`,
  `CoalitionLogic.Formula.Valid`, `CoalitionLogic.Formula.ModelsTheory`,
  `CoalitionLogic.Formula.Entails`, `CoalitionLogic.Formula.ExtEquiv`,
  `CoalitionLogic.Formula.IsPointwiseAt`, `CoalitionLogic.Formula.IsPointwiseIn`,
  `CoalitionLogic.Formula.pointwiseDenote`, `CoalitionLogic.Formula.IsSynchronousAt`: validity
  and theory semantics.
-/

public section

namespace CoalitionLogic

open PaperLib (Semitopology)

universe u u₁ u₂ v w

section ContextLattice

variable {Sig : Signature.{u}} {Point : Type v} [Semitopology Point] {Val : Type w}

/-- Non-global `CompleteLattice` structure on `CtxValuation Sig Point Val` inherited pointwise
from `KleeneThreeChain.mkCompleteLattice` without introducing global order-instance diamonds. -/
@[expose, instance_reducible]
noncomputable def ctxCompleteLattice : CompleteLattice (CtxValuation Sig Point Val) :=
  @Pi.instCompleteLattice ℕ _ fun _ ↦ @Pi.instCompleteLattice Point _ fun _ ↦
    @Pi.instCompleteLattice {O : Set Point // O ∈ Semitopology.nonemptyOpens Point} _ fun _ ↦
      @Pi.instCompleteLattice (Valuation Sig Point Val) _ fun _ ↦
        KleeneThreeChain.mkCompleteLattice

/-- Definitional unfolding of `CoalitionLogic.ctxCompleteLattice`. -/
theorem ctxCompleteLattice_def :
    (ctxCompleteLattice (Sig := Sig) (Point := Point) (Val := Val)) =
      @Pi.instCompleteLattice ℕ _ fun _ ↦ @Pi.instCompleteLattice Point _ fun _ ↦
        @Pi.instCompleteLattice {O : Set Point // O ∈ Semitopology.nonemptyOpens Point} _ fun _ ↦
          @Pi.instCompleteLattice (Valuation Sig Point Val) _ fun _ ↦
            KleeneThreeChain.mkCompleteLattice :=
  rfl

/-- Compatibility of `ctxCompleteLattice` with the standard `Pi.partialOrder`. -/
theorem ctxCompleteLattice_toPartialOrder :
    (ctxCompleteLattice (Sig := Sig) (Point := Point) (Val := Val)).toPartialOrder =
      Pi.partialOrder := by
  refine PartialOrder.ext fun f g ↦ ?_
  change (∀ n p O val,
    @LE.le _ KleeneThreeChain.mkCompleteLattice.toPartialOrder.toLE
      (f n p O val) (g n p O val)) ↔ f ≤ g
  rw [KleeneThreeChain.mkCompleteLattice_toPartialOrder]
  rfl

/-- Pointwise supremum of a set of context valuations in `KleeneThreeChain`. -/
noncomputable def ctxSup (X : Set (CtxValuation Sig Point Val)) :
    CtxValuation Sig Point Val :=
  fun n p O val ↦ KleeneThreeChain.kSup {κ n p O val | κ ∈ X}

lemma ctxSup_def (X : Set (CtxValuation Sig Point Val)) :
    ctxSup X = fun n p O val ↦ KleeneThreeChain.kSup {κ n p O val | κ ∈ X} := by
  rfl

/-- Pointwise infimum of a set of context valuations in `KleeneThreeChain`. -/
noncomputable def ctxInf (X : Set (CtxValuation Sig Point Val)) :
    CtxValuation Sig Point Val :=
  fun n p O val ↦ KleeneThreeChain.kInf {κ n p O val | κ ∈ X}

lemma ctxInf_def (X : Set (CtxValuation Sig Point Val)) :
    ctxInf X = fun n p O val ↦ KleeneThreeChain.kInf {κ n p O val | κ ∈ X} := by
  rfl

@[simp] theorem ctxSup_apply (X : Set (CtxValuation Sig Point Val)) (n : ℕ) (p : Point)
    (O : {O : Set Point // O ∈ Semitopology.nonemptyOpens Point}) (val : Valuation Sig Point Val) :
    ctxSup X n p O val = KleeneThreeChain.kSup ((fun κ : CtxValuation Sig Point Val ↦
      κ n p O val) '' X) := by
  rfl

@[simp] theorem ctxInf_apply (X : Set (CtxValuation Sig Point Val)) (n : ℕ) (p : Point)
    (O : {O : Set Point // O ∈ Semitopology.nonemptyOpens Point}) (val : Valuation Sig Point Val) :
    ctxInf X n p O val = KleeneThreeChain.kInf ((fun κ : CtxValuation Sig Point Val ↦
      κ n p O val) '' X) := by
  rfl

theorem le_ctxSup {X : Set (CtxValuation Sig Point Val)} {κ : CtxValuation Sig Point Val}
    (hκ : κ ∈ X) : κ ≤ ctxSup X := by
  intro n p O val
  exact KleeneThreeChain.le_kSup ⟨κ, hκ, rfl⟩

theorem ctxSup_le {X : Set (CtxValuation Sig Point Val)} {μ : CtxValuation Sig Point Val}
    (hX : ∀ κ ∈ X, κ ≤ μ) : ctxSup X ≤ μ := by
  intro n p O val
  exact KleeneThreeChain.kSup_le (by rintro _ ⟨κ, hκ, rfl⟩; exact hX κ hκ n p O val)

theorem ctxInf_le {X : Set (CtxValuation Sig Point Val)} {κ : CtxValuation Sig Point Val}
    (hκ : κ ∈ X) : ctxInf X ≤ κ := by
  intro n p O val
  exact KleeneThreeChain.kInf_le ⟨κ, hκ, rfl⟩

theorem le_ctxInf {X : Set (CtxValuation Sig Point Val)} {μ : CtxValuation Sig Point Val}
    (hX : ∀ κ ∈ X, μ ≤ κ) : μ ≤ ctxInf X := by
  intro n p O val
  exact KleeneThreeChain.le_kInf (by rintro _ ⟨κ, hκ, rfl⟩; exact hX κ hκ n p O val)

end ContextLattice

namespace Formula

section PrivateHelpers

private lemma kSup_image_mono {α : Type*} {s : Set α} {f g : α → KleeneThreeChain}
    (h : ∀ x ∈ s, f x ≤ g x) :
    KleeneThreeChain.kSup (f '' s) ≤ KleeneThreeChain.kSup (g '' s) :=
  KleeneThreeChain.kSup_le (by
    rintro _ ⟨x, hx, rfl⟩
    exact (h x hx).trans (KleeneThreeChain.le_kSup (Set.mem_image_of_mem g hx)))

private lemma kSup_range_mono {α : Type*} {f g : α → KleeneThreeChain} (h : ∀ x, f x ≤ g x) :
    KleeneThreeChain.kSup (Set.range f) ≤ KleeneThreeChain.kSup (Set.range g) :=
  KleeneThreeChain.kSup_le (by
    rintro _ ⟨x, rfl⟩
    exact (h x).trans (KleeneThreeChain.le_kSup (Set.mem_range_self x)))

private lemma kInf_image_mono {α : Type*} {s : Set α} {f g : α → KleeneThreeChain}
    (h : ∀ x ∈ s, f x ≤ g x) :
    KleeneThreeChain.kInf (f '' s) ≤ KleeneThreeChain.kInf (g '' s) :=
  KleeneThreeChain.le_kInf (by
    rintro _ ⟨x, hx, rfl⟩
    exact (KleeneThreeChain.kInf_le (Set.mem_image_of_mem f hx)).trans (h x hx))

private lemma kInf_range_mono {α : Type*} {f g : α → KleeneThreeChain} (h : ∀ x, f x ≤ g x) :
    KleeneThreeChain.kInf (Set.range f) ≤ KleeneThreeChain.kInf (Set.range g) :=
  KleeneThreeChain.le_kInf (by
    rintro _ ⟨x, rfl⟩
    exact (KleeneThreeChain.kInf_le (Set.mem_range_self x)).trans (h x))

private lemma modT_mono {a b : KleeneThreeChain} (h : a ≤ b) : a.modT ≤ b.modT := by
  cases a <;> cases b <;> revert h <;> decide

private lemma inv_antitone_k3 {a b : KleeneThreeChain} (h : a ≤ b) : b.inv ≤ a.inv := by
  cases a <;> cases b <;> revert h <;> decide

private lemma inv_inv_k3 (x : KleeneThreeChain) : x.inv.inv = x := by
  cases x <;> rfl

private lemma substFVar_conj {Sig : Signature.{u}} {Point : Type v} [Semitopology Point]
    {Val : Type w} (κ : CtxValuation Sig Point Val) (φ ψ : Formula Sig Point Val) :
    (φ.conj ψ).substFVar κ = (φ.substFVar κ).conj (ψ.substFVar κ) := by
  simp [conj_def]

end PrivateHelpers

section DenotationDef

variable {Sig : Signature.{u}} {Point : Type v} [Semitopology Point] {Val : Type w}

/-- Three-valued denotational semantics of a formula over context `(n, p, O, val)` into
`KleeneThreeChain`. Unclosed term variables and free `.fvar` default cleanly to `.bot`. -/
noncomputable def denote (φ : Formula Sig Point Val) (n : ℕ) (p : Point)
    (O : {O : Set Point // O ∈ Semitopology.nonemptyOpens Point})
    (val : Valuation Sig Point Val) : KleeneThreeChain :=
  match φ with
  | .tvB => .mid
  | .eq t₁ t₂ =>
    match t₁.evalOption, t₂.evalOption with
    | some v₁, some v₂ => by classical exact if v₁ = v₂ then .top else .bot
    | _, _ => .bot
  | .pred P args =>
    if h : ∀ j, (args j).evalOption.isSome then
      val P n p (fun j ↦ ((args j).evalOption).get (h j))
    else .bot
  | .neg ψ => (denote ψ n p O val).inv
  | .modT ψ => (denote ψ n p O val).modT
  | .someone ψ => KleeneThreeChain.kSup ((fun p' ↦ denote ψ n p' O val) '' O.1)
  | .quorum ψ =>
    KleeneThreeChain.kSup (Set.range fun O' ↦ denote ψ n p O' val)
  | .exists a ψ =>
    KleeneThreeChain.kSup (Set.range fun v : Val ↦ denote (ψ.substVarVal a v) n p O val)
  | .disj ψ₁ ψ₂ => denote ψ₁ n p O val ⊔ denote ψ₂ n p O val
  | .yesterday ψ => match n with | 0 => .bot | m + 1 => denote ψ m p O val
  | .tomorrow ψ => denote ψ (n + 1) p O val
  | .fvar => .bot
  | .mu ψ =>
    KleeneThreeChain.kInf {c | ∃ κ : CtxValuation Sig Point Val,
      (∀ n' p' O' val', denote (ψ.substFVar κ) n' p' O' val' ≤ κ n' p' O' val') ∧
        κ n p O val = c}
  | .ctxVal κ => κ n p O val
termination_by φ.depth
decreasing_by all_goals
  (simp only [depth_neg, depth_modT, depth_someone, depth_quorum, depth_exists, depth_disj,
    depth_yesterday, depth_tomorrow, depth_mu, depth_substVarTerm, depth_substFVar]; omega)

section DenoteAPI

variable (φ ψ : Formula Sig Point Val) (n : ℕ) (p : Point)
  (O : {O : Set Point // O ∈ Semitopology.nonemptyOpens Point})
  (val : Valuation Sig Point Val) (a : VarSymb) (t₁ t₂ : Term Val) (P : Sig.PredSymb)
  (args : Fin (Sig.arity P) → Term Val) (κ : CtxValuation Sig Point Val)

@[simp] theorem denote_tvB : (tvB : Formula Sig Point Val).denote n p O val = .mid := by
  rw [denote]

theorem denote_eq : (eq t₁ t₂ : Formula Sig Point Val).denote n p O val =
    match t₁.evalOption, t₂.evalOption with
    | some v₁, some v₂ => by classical exact if v₁ = v₂ then .top else .bot
    | _, _ => .bot := by
  rw [denote]
  cases t₁.evalOption <;> cases t₂.evalOption <;> rfl

@[simp] theorem denote_eq_val (v₁ v₂ : Val) :
    (eq (.val v₁) (.val v₂) : Formula Sig Point Val).denote n p O val =
      by classical exact if v₁ = v₂ then .top else .bot := by
  rw [denote_eq, Term.evalOption_val, Term.evalOption_val]

theorem denote_eq_val_eq_top_iff (v₁ v₂ : Val) :
    (eq (.val v₁) (.val v₂) : Formula Sig Point Val).denote n p O val = .top ↔ v₁ = v₂ := by
  rw [denote_eq_val]; classical split_ifs with h <;> simp [h]

theorem denote_eq_val_eq_bot_iff (v₁ v₂ : Val) :
    (eq (.val v₁) (.val v₂) : Formula Sig Point Val).denote n p O val = .bot ↔ v₁ ≠ v₂ := by
  rw [denote_eq_val]; classical split_ifs with h <;> simp [h]

@[simp] theorem isClassical_denote_eq (t₁ t₂ : Term Val) :
    PaperLib.KleeneThreeChain.IsBooleanVal
      ((eq t₁ t₂ : Formula Sig Point Val).denote n p O val) := by
  rw [denote_eq]
  cases t₁.evalOption <;> cases t₂.evalOption
  · exact PaperLib.KleeneThreeChain.isBooleanVal_bot
  · exact PaperLib.KleeneThreeChain.isBooleanVal_bot
  · exact PaperLib.KleeneThreeChain.isBooleanVal_bot
  · dsimp only
    classical split_ifs <;> simp only [PaperLib.KleeneThreeChain.isBooleanVal_top,
      PaperLib.KleeneThreeChain.isBooleanVal_bot]

theorem denote_pred : (pred P args : Formula Sig Point Val).denote n p O val =
    if h : ∀ j, (args j).evalOption.isSome then
      val P n p (fun j ↦ ((args j).evalOption).get (h j))
    else .bot := by
  rw [denote]

@[simp] theorem denote_pred_val (vs : Fin (Sig.arity P) → Val) :
    (pred P (fun j ↦ .val (vs j)) : Formula Sig Point Val).denote n p O val =
      val P n p vs := by
  rw [denote_pred]
  simp

@[simp] theorem denote_neg : φ.neg.denote n p O val = (φ.denote n p O val).inv := by
  rw [denote]

@[simp] theorem denote_modT : φ.modT.denote n p O val = (φ.denote n p O val).modT := by
  rw [denote]

@[simp] theorem denote_someone : φ.someone.denote n p O val =
    KleeneThreeChain.kSup ((fun p' ↦ φ.denote n p' O val) '' O.1) := by
  rw [denote]

@[simp] theorem denote_quorum : φ.quorum.denote n p O val =
    KleeneThreeChain.kSup (Set.range fun O' ↦ φ.denote n p O' val) := by
  rw [denote]

@[simp] theorem denote_exists : (Formula.exists a φ).denote n p O val =
    KleeneThreeChain.kSup (Set.range fun v : Val ↦ (φ.substVarVal a v).denote n p O val) := by
  rw [denote]

@[simp] theorem denote_disj :
    (φ.disj ψ).denote n p O val = φ.denote n p O val ⊔ ψ.denote n p O val := by
  rw [denote]

theorem denote_yesterday : φ.yesterday.denote n p O val =
    match n with | 0 => .bot | m + 1 => φ.denote m p O val := by
  cases n <;> rw [denote]

@[simp] theorem denote_yesterday_zero : φ.yesterday.denote 0 p O val = .bot := by
  rw [denote_yesterday]

@[simp] theorem denote_yesterday_succ (m : ℕ) :
    φ.yesterday.denote (m + 1) p O val = φ.denote m p O val := by
  rw [denote_yesterday]

/-- Range-join characterization of `.yesterday` matching `⋁_{n-1 ≤ n' < n} ⟦φ⟧(n', p, O, val)`. -/
theorem denote_yesterday_eq_kSup_Ico : φ.yesterday.denote n p O val =
    KleeneThreeChain.kSup {c | ∃ n' : ℕ, n - 1 ≤ n' ∧ n' < n ∧ φ.denote n' p O val = c} := by
  cases n with
  | zero =>
    have h : {c | ∃ n' : ℕ, 0 - 1 ≤ n' ∧ n' < 0 ∧ φ.denote n' p O val = c} = ∅ := by
      ext c; simp
    rw [h]; simp
  | succ m =>
    have h : {c | ∃ n' : ℕ, (m + 1) - 1 ≤ n' ∧ n' < m + 1 ∧ φ.denote n' p O val = c} =
        {φ.denote m p O val} := by
      ext c; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Nat.add_sub_cancel]
      constructor
      · rintro ⟨n', h1, h2, rfl⟩
        have : n' = m := by omega
        subst this
        rfl
      · rintro rfl; exact ⟨m, le_rfl, Nat.lt_succ_self m, rfl⟩
    rw [h]; simp

@[simp] theorem denote_tomorrow : φ.tomorrow.denote n p O val = φ.denote (n + 1) p O val := by
  rw [denote]

@[simp] theorem denote_fvar : (fvar : Formula Sig Point Val).denote n p O val = .bot := by
  rw [denote]

theorem denote_mu : φ.mu.denote n p O val =
    KleeneThreeChain.kInf {c | ∃ κ : CtxValuation Sig Point Val,
      (∀ n' p' O' val', (φ.substFVar κ).denote n' p' O' val' ≤ κ n' p' O' val') ∧
        κ n p O val = c} := by
  rw [denote]

@[simp] theorem denote_ctxVal : (ctxVal κ).denote n p O val = κ n p O val := by
  rw [denote]

end DenoteAPI

end DenotationDef

section SubstitutionAndPushforward

variable {Sig : Signature.{u}} {Sig₁ : Signature.{u₁}} {Sig₂ : Signature.{u₂}}
  {Point : Type v} [Semitopology Point] {Val : Type w}

/-- Replacing free `.fvar` by the constant `⊥` context valuation preserves denotation for all
formulas. -/
theorem denote_substFVar_bot (φ : Formula Sig Point Val) (n : ℕ) (p : Point)
    (O : {O : Set Point // O ∈ Semitopology.nonemptyOpens Point})
    (val : Valuation Sig Point Val) :
    (φ.substFVar (fun _ _ _ _ ↦ .bot)).denote n p O val = φ.denote n p O val := by
  match φ with
  | .tvB | .eq _ _ | .pred _ _ | .fvar | .mu _ | .ctxVal _ => simp
  | .neg ψ => rw [substFVar_neg, denote_neg, denote_neg, denote_substFVar_bot ψ n p O val]
  | .modT ψ => rw [substFVar_modT, denote_modT, denote_modT, denote_substFVar_bot ψ n p O val]
  | .someone ψ =>
    rw [substFVar_someone, denote_someone, denote_someone]
    congr 1; ext c; simp [denote_substFVar_bot ψ n _ O val]
  | .quorum ψ =>
    rw [substFVar_quorum, denote_quorum, denote_quorum]
    congr 1; ext c; simp [denote_substFVar_bot ψ n p _ val]
  | .exists a ψ =>
    rw [substFVar_exists, denote_exists, denote_exists]
    congr 1; ext c; simp only [Set.mem_range]
    constructor <;> rintro ⟨v, hv⟩ <;> refine ⟨v, ?_⟩
    · rwa [substVarVal_substFVar, denote_substFVar_bot (ψ.substVarVal a v) n p O val] at hv
    · rwa [substVarVal_substFVar, denote_substFVar_bot (ψ.substVarVal a v) n p O val]
  | .disj ψ₁ ψ₂ =>
    rw [substFVar_disj, denote_disj, denote_disj,
      denote_substFVar_bot ψ₁ n p O val, denote_substFVar_bot ψ₂ n p O val]
  | .yesterday ψ =>
    rw [substFVar_yesterday, denote_yesterday, denote_yesterday]
    cases n with
    | zero => rfl
    | succ m => exact denote_substFVar_bot ψ m p O val
  | .tomorrow ψ =>
    rw [substFVar_tomorrow, denote_tomorrow, denote_tomorrow,
      denote_substFVar_bot ψ (n + 1) p O val]
termination_by φ.depth
decreasing_by all_goals
  (simp only [depth_neg, depth_modT, depth_someone, depth_quorum, depth_exists, depth_disj,
    depth_yesterday, depth_tomorrow, depth_substVarTerm]; omega)

/-- Fixedpoint substitution `substFVar κ` leaves denotation unchanged when `.fvar` has no free
occurrence in `φ`. -/
theorem denote_substFVar_of_hasFreeFVar_eq_false {φ : Formula Sig Point Val}
    (h : φ.hasFreeFVar = false) (κ : CtxValuation Sig Point Val) (n : ℕ) (p : Point)
    (O : {O : Set Point // O ∈ Semitopology.nonemptyOpens Point})
    (val : Valuation Sig Point Val) :
    (φ.substFVar κ).denote n p O val = φ.denote n p O val := by
  match φ with
  | .tvB | .eq _ _ | .pred _ _ | .mu _ | .ctxVal _ => simp
  | .fvar => simp at h
  | .neg ψ =>
    rw [substFVar_neg, denote_neg, denote_neg,
      denote_substFVar_of_hasFreeFVar_eq_false (by simpa using h) κ n p O val]
  | .modT ψ =>
    rw [substFVar_modT, denote_modT, denote_modT,
      denote_substFVar_of_hasFreeFVar_eq_false (by simpa using h) κ n p O val]
  | .someone ψ =>
    rw [substFVar_someone, denote_someone, denote_someone]
    congr 1; ext c; simp [denote_substFVar_of_hasFreeFVar_eq_false (by simpa using h) κ]
  | .quorum ψ =>
    rw [substFVar_quorum, denote_quorum, denote_quorum]
    congr 1; ext c; simp [denote_substFVar_of_hasFreeFVar_eq_false (by simpa using h) κ]
  | .exists a ψ =>
    rw [substFVar_exists, denote_exists, denote_exists]
    have hψ : ψ.hasFreeFVar = false := by simpa using h
    congr 1; ext c; simp only [Set.mem_range]
    constructor <;> rintro ⟨v, hv⟩ <;> refine ⟨v, ?_⟩
    · rwa [substVarVal_substFVar,
        denote_substFVar_of_hasFreeFVar_eq_false (by simpa [hasFreeFVar_substVarVal] using hψ)]
        at hv
    · rwa [substVarVal_substFVar,
        denote_substFVar_of_hasFreeFVar_eq_false (by simpa [hasFreeFVar_substVarVal] using hψ)]
  | .disj ψ₁ ψ₂ =>
    simp only [hasFreeFVar_disj, Bool.or_eq_false_iff] at h
    rw [substFVar_disj, denote_disj, denote_disj,
      denote_substFVar_of_hasFreeFVar_eq_false h.1 κ n p O val,
      denote_substFVar_of_hasFreeFVar_eq_false h.2 κ n p O val]
  | .yesterday ψ =>
    rw [substFVar_yesterday, denote_yesterday, denote_yesterday]
    cases n with
    | zero => rfl
    | succ m => exact denote_substFVar_of_hasFreeFVar_eq_false (by simpa using h) κ m p O val
  | .tomorrow ψ =>
    rw [substFVar_tomorrow, denote_tomorrow, denote_tomorrow,
      denote_substFVar_of_hasFreeFVar_eq_false (by simpa using h) κ (n + 1) p O val]
termination_by φ.depth
decreasing_by all_goals
  (simp only [depth_neg, depth_modT, depth_someone, depth_quorum, depth_exists, depth_disj,
    depth_yesterday, depth_tomorrow, depth_substVarTerm]; omega)

private theorem denote_map_substFVar (h : Signature.Hom Sig₁ Sig₂)
    (φ : Formula Sig₁ Point Val) (κ₁ : CtxValuation Sig₁ Point Val)
    (κ₂ : CtxValuation Sig₂ Point Val) (val : Valuation Sig₂ Point Val)
    (hκ : ∀ n' p' O', κ₁ n' p' O' (Valuation.pullback h val) = κ₂ n' p' O' val)
    (n : ℕ) (p : Point)
    (O : {O : Set Point // O ∈ Semitopology.nonemptyOpens Point}) :
    ((φ.map h).substFVar κ₂).denote n p O val =
      (φ.substFVar κ₁).denote n p O (Valuation.pullback h val) := by
  match φ with
  | .tvB => simp
  | .eq _ _ => simp [denote_eq]
  | .pred P args =>
    rw [map_pred, substFVar_pred, substFVar_pred, denote_pred, denote_pred]
    have hsome : (∀ j : Fin (Sig₂.arity (h P)),
        (args (Fin.cast (h.arity_apply P) j)).evalOption.isSome) ↔
        (∀ k, (args k).evalOption.isSome) := by
      refine ⟨fun hj k ↦ ?_, fun hk j ↦ hk _⟩
      have := hj (Fin.cast (h.arity_apply P).symm k)
      simpa using this
    by_cases hj : ∀ j : Fin (Sig₂.arity (h P)),
        (args (Fin.cast (h.arity_apply P) j)).evalOption.isSome
    · have hk : ∀ k, (args k).evalOption.isSome := hsome.mp hj
      rw [dite_eq_left hj, dite_eq_left hk, valuation_pullback_apply]
    · have hk : ¬ ∀ k, (args k).evalOption.isSome := fun hk ↦ hj (hsome.mpr hk)
      rw [dite_eq_right hj, dite_eq_right hk]
  | .neg ψ =>
    rw [map_neg, substFVar_neg, substFVar_neg, denote_neg, denote_neg,
      denote_map_substFVar h ψ κ₁ κ₂ val hκ n p O]
  | .modT ψ =>
    rw [map_modT, substFVar_modT, substFVar_modT, denote_modT, denote_modT,
      denote_map_substFVar h ψ κ₁ κ₂ val hκ n p O]
  | .someone ψ =>
    rw [map_someone, substFVar_someone, substFVar_someone, denote_someone, denote_someone]
    congr 1; ext c; simp [denote_map_substFVar h ψ κ₁ κ₂ val hκ n _ O]
  | .quorum ψ =>
    rw [map_quorum, substFVar_quorum, substFVar_quorum, denote_quorum, denote_quorum]
    congr 1; ext c; simp [denote_map_substFVar h ψ κ₁ κ₂ val hκ n p _]
  | .exists a ψ =>
    rw [map_exists, substFVar_exists, substFVar_exists, denote_exists, denote_exists]
    have hstep (v : Val) :
        (substVarVal a v (substFVar κ₂ (map h ψ))).denote n p O val =
          (substVarVal a v (substFVar κ₁ ψ)).denote n p O (Valuation.pullback h val) := by
      rw [substVarVal_substFVar, substVarVal_substFVar, substVarVal_map]
      exact denote_map_substFVar h (ψ.substVarVal a v) κ₁ κ₂ val hκ n p O
    congr 1; ext c; simp only [Set.mem_range]
    constructor <;> rintro ⟨v, hv⟩ <;> refine ⟨v, ?_⟩
    · exact (hstep v).symm.trans hv
    · exact (hstep v).trans hv
  | .disj ψ₁ ψ₂ =>
    rw [map_disj, substFVar_disj, substFVar_disj, denote_disj, denote_disj,
      denote_map_substFVar h ψ₁ κ₁ κ₂ val hκ n p O,
      denote_map_substFVar h ψ₂ κ₁ κ₂ val hκ n p O]
  | .yesterday ψ =>
    rw [map_yesterday, substFVar_yesterday, substFVar_yesterday, denote_yesterday, denote_yesterday]
    cases n with
    | zero => rfl
    | succ m => exact denote_map_substFVar h ψ κ₁ κ₂ val hκ m p O
  | .tomorrow ψ =>
    rw [map_tomorrow, substFVar_tomorrow, substFVar_tomorrow, denote_tomorrow, denote_tomorrow,
      denote_map_substFVar h ψ κ₁ κ₂ val hκ (n + 1) p O]
  | .fvar => simp [hκ]
  | .ctxVal _ => simp
  | .mu ψ =>
    rw [map_mu, substFVar_mu, substFVar_mu, denote_mu, denote_mu]
    apply le_antisymm
    · refine KleeneThreeChain.le_kInf ?_
      rintro _ ⟨κ₁', hpre₁, rfl⟩
      classical
      let κ₂' : CtxValuation Sig₂ Point Val :=
        fun n' p' O' val' ↦ if val' = val then κ₁' n' p' O' (Valuation.pullback h val) else .top
      refine KleeneThreeChain.kInf_le ⟨κ₂', ?_, by simp [κ₂']⟩
      intro n' p' O' val'
      by_cases hv : val' = val
      · subst hv
        have hcongr : ∀ n'' p'' O'',
            κ₁' n'' p'' O'' (Valuation.pullback h val') = κ₂' n'' p'' O'' val' := by
          intro n'' p'' O''; simp [κ₂']
        rw [denote_map_substFVar h ψ κ₁' κ₂' val' hcongr n' p' O']
        simpa [κ₂'] using hpre₁ n' p' O' (Valuation.pullback h val')
      · simp only [κ₂', hv, ↓reduceIte]
        exact le_top
    · refine KleeneThreeChain.le_kInf ?_
      rintro _ ⟨κ₂', hpre₂, rfl⟩
      classical
      let κ₁' : CtxValuation Sig₁ Point Val :=
        fun n' p' O' val' ↦ if val' = Valuation.pullback h val then κ₂' n' p' O' val else .top
      refine KleeneThreeChain.kInf_le ⟨κ₁', ?_, by simp [κ₁']⟩
      intro n' p' O' val'
      by_cases hv : val' = Valuation.pullback h val
      · subst hv
        have hcongr : ∀ n'' p'' O'',
            κ₁' n'' p'' O'' (Valuation.pullback h val) = κ₂' n'' p'' O'' val := by
          intro n'' p'' O''; simp [κ₁']
        rw [← denote_map_substFVar h ψ κ₁' κ₂' val hcongr n' p' O']
        simpa [κ₁'] using hpre₂ n' p' O' val
      · simp only [κ₁', hv, ↓reduceIte]
        exact le_top
termination_by φ.depth
decreasing_by all_goals
  (simp only [depth_neg, depth_modT, depth_someone, depth_quorum, depth_exists, depth_disj,
    depth_yesterday, depth_tomorrow, depth_mu, depth_substVarTerm]; omega)

/-- Signature pushforward commutes with pullback of valuations under denotational semantics. -/
@[simp] theorem denote_map (h : Signature.Hom Sig₁ Sig₂) (φ : Formula Sig₁ Point Val) (n : ℕ)
    (p : Point) (O : {O : Set Point // O ∈ Semitopology.nonemptyOpens Point})
    (val : Valuation Sig₂ Point Val) :
    (φ.map h).denote n p O val = φ.denote n p O (Valuation.pullback h val) := by
  have h1 := denote_substFVar_bot (φ.map h) n p O val
  have h2 := denote_substFVar_bot φ n p O (Valuation.pullback h val)
  have h3 := denote_map_substFVar h φ (fun _ _ _ _ ↦ .bot) (fun _ _ _ _ ↦ .bot) val
    (fun _ _ _ ↦ rfl) n p O
  exact h1.symm.trans (h3.trans h2)

end SubstitutionAndPushforward

section MonotonicityAndFixedpoint

variable {Sig : Signature.{u}} {Point : Type v} [Semitopology Point] {Val : Type w}

private theorem denote_substFVar_mono_and_anti (φ : Formula Sig Point Val)
    (κ₁ κ₂ : CtxValuation Sig Point Val) (hκ : ∀ n p O val, κ₁ n p O val ≤ κ₂ n p O val) :
    (φ.IsPositive → ∀ n p O val,
      (φ.substFVar κ₁).denote n p O val ≤ (φ.substFVar κ₂).denote n p O val) ∧
    (φ.IsNegative → ∀ n p O val,
      (φ.substFVar κ₂).denote n p O val ≤ (φ.substFVar κ₁).denote n p O val) := by
  match φ with
  | .tvB | .eq _ _ | .pred _ _ | .mu _ | .ctxVal _ =>
    exact ⟨fun _ _ _ _ _ ↦ by simp, fun _ _ _ _ _ ↦ by simp⟩
  | .fvar =>
    exact ⟨fun _ n p O val ↦ by simpa using hκ n p O val, fun h ↦ absurd h not_isNegative_fvar⟩
  | .neg ψ =>
    have ih := denote_substFVar_mono_and_anti ψ κ₁ κ₂ hκ
    exact ⟨fun h n p O val ↦ by
        simpa using inv_antitone_k3 (ih.2 ((isPositive_neg ψ).mp h) n p O val),
      fun h n p O val ↦ by
        simpa using inv_antitone_k3 (ih.1 ((isNegative_neg ψ).mp h) n p O val)⟩
  | .modT ψ =>
    have ih := denote_substFVar_mono_and_anti ψ κ₁ κ₂ hκ
    exact ⟨fun h n p O val ↦ by
        simpa using modT_mono (ih.1 ((isPositive_modT ψ).mp h) n p O val),
      fun h n p O val ↦ by
        simpa using modT_mono (ih.2 ((isNegative_modT ψ).mp h) n p O val)⟩
  | .someone ψ =>
    have ih := denote_substFVar_mono_and_anti ψ κ₁ κ₂ hκ
    refine ⟨fun h n p O val ↦ ?_, fun h n p O val ↦ ?_⟩
    · simpa [substFVar_someone, denote_someone] using
        kSup_image_mono (s := O.1) fun p' _ ↦ ih.1 ((isPositive_someone ψ).mp h) n p' O val
    · simpa [substFVar_someone, denote_someone] using
        kSup_image_mono (s := O.1) fun p' _ ↦ ih.2 ((isNegative_someone ψ).mp h) n p' O val
  | .quorum ψ =>
    have ih := denote_substFVar_mono_and_anti ψ κ₁ κ₂ hκ
    refine ⟨fun h n p O val ↦ ?_, fun h n p O val ↦ ?_⟩
    · simpa [substFVar_quorum, denote_quorum] using
        kSup_range_mono fun O' ↦ ih.1 ((isPositive_quorum ψ).mp h) n p O' val
    · simpa [substFVar_quorum, denote_quorum] using
        kSup_range_mono fun O' ↦ ih.2 ((isNegative_quorum ψ).mp h) n p O' val
  | .exists a ψ =>
    refine ⟨fun h n p O val ↦ ?_, fun h n p O val ↦ ?_⟩
    · simp only [substFVar_exists, denote_exists]
      refine kSup_range_mono fun v ↦ ?_
      rw [substVarVal_substFVar, substVarVal_substFVar]
      exact (denote_substFVar_mono_and_anti (ψ.substVarVal a v) κ₁ κ₂ hκ).1
        ((isPositive_substVarVal ψ a v).mpr ((isPositive_exists ψ a).mp h)) n p O val
    · simp only [substFVar_exists, denote_exists]
      refine kSup_range_mono fun v ↦ ?_
      rw [substVarVal_substFVar, substVarVal_substFVar]
      exact (denote_substFVar_mono_and_anti (ψ.substVarVal a v) κ₁ κ₂ hκ).2
        ((isNegative_substVarVal ψ a v).mpr ((isNegative_exists ψ a).mp h)) n p O val
  | .disj ψ₁ ψ₂ =>
    have ih₁ := denote_substFVar_mono_and_anti ψ₁ κ₁ κ₂ hκ
    have ih₂ := denote_substFVar_mono_and_anti ψ₂ κ₁ κ₂ hκ
    refine ⟨fun h n p O val ↦ ?_, fun h n p O val ↦ ?_⟩
    · simp only [isPositive_disj] at h
      simpa using sup_le_sup (ih₁.1 h.1 n p O val) (ih₂.1 h.2 n p O val)
    · simp only [isNegative_disj] at h
      simpa using sup_le_sup (ih₁.2 h.1 n p O val) (ih₂.2 h.2 n p O val)
  | .yesterday ψ =>
    have ih := denote_substFVar_mono_and_anti ψ κ₁ κ₂ hκ
    refine ⟨fun h n p O val ↦ ?_, fun h n p O val ↦ ?_⟩
    · cases n with
      | zero => simp only [substFVar_yesterday, denote_yesterday_zero, le_refl]
      | succ m =>
        simp only [substFVar_yesterday, denote_yesterday_succ]
        exact ih.1 ((isPositive_yesterday ψ).mp h) m p O val
    · cases n with
      | zero => simp only [substFVar_yesterday, denote_yesterday_zero, le_refl]
      | succ m =>
        simp only [substFVar_yesterday, denote_yesterday_succ]
        exact ih.2 ((isNegative_yesterday ψ).mp h) m p O val
  | .tomorrow ψ =>
    have ih := denote_substFVar_mono_and_anti ψ κ₁ κ₂ hκ
    exact ⟨fun h n p O val ↦ by simpa using ih.1 ((isPositive_tomorrow ψ).mp h) (n + 1) p O val,
      fun h n p O val ↦ by simpa using ih.2 ((isNegative_tomorrow ψ).mp h) (n + 1) p O val⟩
termination_by φ.depth
decreasing_by all_goals
  (simp only [depth_neg, depth_modT, depth_someone, depth_quorum, depth_exists, depth_disj,
    depth_yesterday, depth_tomorrow, depth_substVarTerm]; omega)

/-- Monotonicity of positive formulas under `.fvar` substitution. -/
theorem denote_substFVar_mono {φ : Formula Sig Point Val} (hφ : φ.IsPositive)
    {κ₁ κ₂ : CtxValuation Sig Point Val} (hκ : ∀ n p O val, κ₁ n p O val ≤ κ₂ n p O val) :
    ∀ n p O val, (φ.substFVar κ₁).denote n p O val ≤ (φ.substFVar κ₂).denote n p O val :=
  (denote_substFVar_mono_and_anti φ κ₁ κ₂ hκ).1 hφ

/-- Antimonotonicity of negative formulas under `.fvar` substitution. -/
theorem denote_substFVar_anti {φ : Formula Sig Point Val} (hφ : φ.IsNegative)
    {κ₁ κ₂ : CtxValuation Sig Point Val} (hκ : ∀ n p O val, κ₁ n p O val ≤ κ₂ n p O val) :
    ∀ n p O val, (φ.substFVar κ₂).denote n p O val ≤ (φ.substFVar κ₁).denote n p O val :=
  (denote_substFVar_mono_and_anti φ κ₁ κ₂ hκ).2 hφ

/-- Any pre-fixedpoint `κ` bounds `φ.mu.denote` from above. -/
theorem denote_mu_le {φ : Formula Sig Point Val} {κ : CtxValuation Sig Point Val}
    (hκ : ∀ n p O val, (φ.substFVar κ).denote n p O val ≤ κ n p O val) :
    ∀ n p O val, φ.mu.denote n p O val ≤ κ n p O val := by
  intro n p O val
  rw [denote_mu]
  exact KleeneThreeChain.kInf_le ⟨κ, hκ, rfl⟩

/-- When `φ` is positive, `φ.mu.denote` is a pre-fixedpoint of `fun κ ↦ (φ.substFVar κ).denote`. -/
theorem denote_substFVar_mu_le {φ : Formula Sig Point Val} (hφ : φ.IsPositive) :
    ∀ n p O val, (φ.substFVar φ.mu.denote).denote n p O val ≤ φ.mu.denote n p O val := by
  intro n p O val
  rw [denote_mu]
  refine KleeneThreeChain.le_kInf ?_
  rintro _ ⟨κ, hκ, rfl⟩
  exact (denote_substFVar_mono hφ (denote_mu_le hκ) n p O val).trans (hκ n p O val)

/-- When `φ` is positive, `φ.mu.denote` is bounded above by its one-step unfolding. -/
theorem le_denote_mu {φ : Formula Sig Point Val} (hφ : φ.IsPositive) :
    ∀ n p O val, φ.mu.denote n p O val ≤ (φ.substFVar φ.mu.denote).denote n p O val := by
  apply denote_mu_le
  intro n p O val
  exact denote_substFVar_mono hφ (denote_substFVar_mu_le hφ) n p O val

/-- Knaster–Tarski fixedpoint equation for `.mu` on positive formula bodies. -/
theorem denote_mu_unfold {φ : Formula Sig Point Val} (hφ : φ.IsPositive) (n : ℕ) (p : Point)
    (O : {O : Set Point // O ∈ Semitopology.nonemptyOpens Point})
    (val : Valuation Sig Point Val) :
    φ.mu.denote n p O val = (φ.substFVar φ.mu.denote).denote n p O val :=
  le_antisymm (le_denote_mu hφ n p O val) (denote_substFVar_mu_le hφ n p O val)

end MonotonicityAndFixedpoint

section DerivedDenotations

variable {Sig : Signature.{u}} {Point : Type v} [Semitopology Point] {Val : Type w}
  (φ ψ : Formula Sig Point Val) (a : VarSymb) (t₁ t₂ : Term Val) (P : Sig.PredSymb)
  (hP : Sig.arity P = 1) (n : ℕ) (p : Point)
  (O : {O : Set Point // O ∈ Semitopology.nonemptyOpens Point})
  (val : Valuation Sig Point Val)

@[simp] theorem denote_tvF : (tvF : Formula Sig Point Val).denote n p O val = .bot := by
  simp [tvF_def]

@[simp] theorem denote_tvT : (tvT : Formula Sig Point Val).denote n p O val = .top := by
  simp [tvT_def]

@[simp] theorem denote_neq :
    (neq t₁ t₂ : Formula Sig Point Val).denote n p O val =
      ((eq t₁ t₂ : Formula Sig Point Val).denote n p O val).inv := by
  simp [neq_def]

theorem denote_neq_val (v₁ v₂ : Val) :
    (neq (.val v₁) (.val v₂) : Formula Sig Point Val).denote n p O val =
      by classical exact if v₁ = v₂ then .bot else .top := by
  rw [denote_neq, denote_eq_val]; classical split_ifs <;> rfl

@[simp] theorem denote_conj :
    (φ.conj ψ).denote n p O val = φ.denote n p O val ⊓ ψ.denote n p O val := by
  rw [conj_def, denote_neg, denote_disj, denote_neg, denote_neg]
  cases φ.denote n p O val <;> cases ψ.denote n p O val <;> rfl

@[simp] theorem denote_modF :
    φ.modF.denote n p O val = (φ.denote n p O val).modF := by
  simp [modF_def, KleeneThreeChain.modF_eq_modT_inv]

@[simp] theorem denote_modB :
    φ.modB.denote n p O val = (φ.denote n p O val).modB := by
  rw [modB_def, denote_conj, denote_neg, denote_neg, denote_modT, denote_modF]
  cases φ.denote n p O val <;> rfl

@[simp] theorem denote_modTB :
    φ.modTB.denote n p O val = (φ.denote n p O val).modTB := by
  simp [modTB_def, KleeneThreeChain.modTB_eq_inv_modT_inv]

@[simp] theorem denote_modTF :
    φ.modTF.denote n p O val = (φ.denote n p O val).modTF := by
  simp [modTF_def, KleeneThreeChain.modTF_eq_sup_modT_modF]

@[simp] theorem denote_modFB :
    φ.modFB.denote n p O val = (φ.denote n p O val).modFB := by
  simp [modFB_def, KleeneThreeChain.modFB_eq_sup_modF_modB]

@[simp] theorem denote_weakImp :
    (φ.weakImp ψ).denote n p O val = (φ.denote n p O val).weakImp (ψ.denote n p O val) := by
  simp [weakImp_def, KleeneThreeChain.weakImp_def]

@[simp] theorem denote_strongImp :
    (φ.strongImp ψ).denote n p O val = (φ.denote n p O val).strongImp (ψ.denote n p O val) := by
  simp [strongImp_def, KleeneThreeChain.strongImp_def]

@[simp] theorem denote_literalEq :
    (φ.literalEq ψ).denote n p O val =
      (φ.denote n p O val).literalEq (ψ.denote n p O val) := by
  simp [literalEq_def, KleeneThreeChain.literalEq_def]

@[simp] theorem denote_all : (all a φ).denote n p O val =
    KleeneThreeChain.kInf (Set.range fun v : Val ↦ (φ.substVarVal a v).denote n p O val) := by
  rw [all_def, denote_neg, denote_exists, KleeneThreeChain.inv_kSup]
  congr 1; ext c; simp only [Set.mem_image, Set.mem_range, substVarVal_neg, denote_neg]
  constructor
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
    exact ⟨v, (inv_inv_k3 _).symm⟩
  · rintro ⟨v, rfl⟩
    exact ⟨((φ.substVarVal a v).denote n p O val).inv, ⟨v, rfl⟩, inv_inv_k3 _⟩

@[simp] theorem denote_everyone : φ.everyone.denote n p O val =
    KleeneThreeChain.kInf ((fun p' ↦ φ.denote n p' O val) '' O.1) := by
  rw [everyone_def, denote_neg, denote_someone, KleeneThreeChain.inv_kSup]
  congr 1; ext c; simp only [Set.mem_image, denote_neg]
  constructor
  · rintro ⟨_, ⟨p', hp', rfl⟩, rfl⟩
    exact ⟨p', hp', (inv_inv_k3 _).symm⟩
  · rintro ⟨p', hp', rfl⟩
    exact ⟨(φ.denote n p' O val).inv, ⟨p', hp', rfl⟩, inv_inv_k3 _⟩

@[simp] theorem denote_coquorum : φ.coquorum.denote n p O val =
    KleeneThreeChain.kInf (Set.range fun O' ↦ φ.denote n p O' val) := by
  rw [coquorum_def, denote_neg, denote_quorum, KleeneThreeChain.inv_kSup]
  congr 1; ext c; simp only [Set.mem_image, Set.mem_range, denote_neg]
  constructor
  · rintro ⟨_, ⟨O', rfl⟩, rfl⟩
    exact ⟨O', (inv_inv_k3 _).symm⟩
  · rintro ⟨O', rfl⟩
    exact ⟨(φ.denote n p O' val).inv, ⟨O', rfl⟩, inv_inv_k3 _⟩

theorem denote_quorumBox : φ.quorumBox.denote n p O val =
    KleeneThreeChain.kSup (Set.range fun O' ↦
      KleeneThreeChain.kInf ((fun p' ↦ φ.denote n p' O' val) '' O'.1)) := by
  simp [quorumBox_def]

theorem denote_coquorumDia : φ.coquorumDia.denote n p O val =
    KleeneThreeChain.kInf (Set.range fun O' ↦
      KleeneThreeChain.kSup ((fun p' ↦ φ.denote n p' O' val) '' O'.1)) := by
  simp [coquorumDia_def]

theorem denote_someoneAll : φ.someoneAll.denote n p O val =
    KleeneThreeChain.kSup (Set.range fun O' ↦
      KleeneThreeChain.kSup ((fun p' ↦ φ.denote n p' O' val) '' O'.1)) := by
  simp [someoneAll_def]

theorem denote_everyoneAll : φ.everyoneAll.denote n p O val =
    KleeneThreeChain.kInf (Set.range fun O' ↦
      KleeneThreeChain.kInf ((fun p' ↦ φ.denote n p' O' val) '' O'.1)) := by
  simp [everyoneAll_def]

/-- Denotation of `sometime φ`: supremum over all strict future stages `n' > n`. -/
theorem denote_sometime {φ : Formula Sig Point Val} (hφ : φ.hasFreeFVar = false)
    (n : ℕ) (p : Point) (O : {O : Set Point // O ∈ Semitopology.nonemptyOpens Point})
    (val : Valuation Sig Point Val) :
    φ.sometime.denote n p O val =
      KleeneThreeChain.kSup {c | ∃ n' > n, φ.denote n' p O val = c} := by
  rw [sometime_def]
  have hpos : (tomorrow (disj φ fvar)).IsPositive := by
    simp [isPositive_of_hasFreeFVar_eq_false hφ]
  apply le_antisymm
  · let F : CtxValuation Sig Point Val := fun n' p' O' val' ↦
      KleeneThreeChain.kSup {c | ∃ m > n', φ.denote m p' O' val' = c}
    refine denote_mu_le (κ := F) (fun n' p' O' val' ↦ ?_) n p O val
    rw [substFVar_tomorrow, substFVar_disj, substFVar_fvar, denote_tomorrow, denote_disj,
      denote_ctxVal, denote_substFVar_of_hasFreeFVar_eq_false hφ]
    refine sup_le ?_ ?_
    · exact KleeneThreeChain.le_kSup ⟨n' + 1, Nat.lt_succ_self n', rfl⟩
    · refine KleeneThreeChain.kSup_le ?_
      rintro c ⟨m, hm, rfl⟩
      exact KleeneThreeChain.le_kSup ⟨m, Nat.lt_trans (Nat.lt_succ_self n') hm, rfl⟩
  · refine KleeneThreeChain.kSup_le ?_
    rintro c ⟨m, hm, rfl⟩
    have step : ∀ k n₀, φ.denote (n₀ + k + 1) p O val ≤
        (tomorrow (disj φ fvar)).mu.denote n₀ p O val := by
      intro k
      induction k with
      | zero =>
        intro n₀
        rw [denote_mu_unfold hpos, substFVar_tomorrow, substFVar_disj, substFVar_fvar,
          denote_tomorrow, denote_disj, denote_substFVar_of_hasFreeFVar_eq_false hφ]
        exact le_sup_left
      | succ k ih =>
        intro n₀
        rw [denote_mu_unfold hpos, substFVar_tomorrow, substFVar_disj, substFVar_fvar,
          denote_tomorrow, denote_disj, denote_ctxVal,
          denote_substFVar_of_hasFreeFVar_eq_false hφ]
        have hstep : n₀ + (k + 1) + 1 = (n₀ + 1) + k + 1 := by omega
        rw [hstep]
        exact (ih (n₀ + 1)).trans le_sup_right
    have hm' : m = n + (m - n - 1) + 1 := by omega
    rw [hm']
    exact step (m - n - 1) n

/-- Denotation of `forever φ`: infimum over all strict future stages `n' > n`. -/
theorem denote_forever {φ : Formula Sig Point Val} (hφ : φ.hasFreeFVar = false)
    (n : ℕ) (p : Point) (O : {O : Set Point // O ∈ Semitopology.nonemptyOpens Point})
    (val : Valuation Sig Point Val) :
    φ.forever.denote n p O val =
      KleeneThreeChain.kInf {c | ∃ n' > n, φ.denote n' p O val = c} := by
  rw [forever_def, denote_neg, denote_sometime (by simpa using hφ), KleeneThreeChain.inv_kSup]
  congr 1; ext c; simp only [Set.mem_image, Set.mem_ofPred_eq, denote_neg]
  constructor
  · rintro ⟨_, ⟨n', hn', rfl⟩, rfl⟩
    exact ⟨n', hn', (inv_inv_k3 _).symm⟩
  · rintro ⟨n', hn', rfl⟩
    exact ⟨(φ.denote n' p O val).inv, ⟨n', hn', rfl⟩, inv_inv_k3 _⟩

/-- The naive least fixedpoint `foreverNaive φ := μ X, ○ (φ ∧ X)` collapses identically to `.bot`
at every context. -/
@[simp] theorem denote_foreverNaive_eq_bot (φ : Formula Sig Point Val) (n : ℕ) (p : Point)
    (O : {O : Set Point // O ∈ Semitopology.nonemptyOpens Point})
    (val : Valuation Sig Point Val) :
    φ.foreverNaive.denote n p O val = .bot := by
  rw [foreverNaive_def]
  have hle : (tomorrow (conj φ fvar)).mu.denote n p O val ≤ .bot := by
    refine denote_mu_le (κ := fun _ _ _ _ ↦ .bot) (fun n' p' O' val' ↦ ?_) n p O val
    rw [substFVar_tomorrow, substFVar_conj, substFVar_fvar, denote_tomorrow, denote_conj,
      denote_ctxVal]
    exact min_le_right _ _
  exact le_bot_iff.mp hle

/-- Denotation of `infinitely φ`: `⋀_{n' > n} ⋁_{n'' > n'} ⟦φ⟧(n'', p, O, val)`. -/
theorem denote_infinitely {φ : Formula Sig Point Val} (hφ : φ.hasFreeFVar = false)
    (n : ℕ) (p : Point) (O : {O : Set Point // O ∈ Semitopology.nonemptyOpens Point})
    (val : Valuation Sig Point Val) :
    φ.infinitely.denote n p O val = KleeneThreeChain.kInf {c | ∃ n' > n,
      KleeneThreeChain.kSup {d | ∃ n'' > n', φ.denote n'' p O val = d} = c} := by
  rw [infinitely_def, denote_forever (by simp)]
  congr 1; ext c; simp [denote_sometime hφ]

/-- Denotation of `finally φ`: `⋁_{n' > n} ⋀_{n'' > n'} ⟦φ⟧(n'', p, O, val)`. -/
theorem denote_finally {φ : Formula Sig Point Val} (hφ : φ.hasFreeFVar = false)
    (n : ℕ) (p : Point) (O : {O : Set Point // O ∈ Semitopology.nonemptyOpens Point})
    (val : Valuation Sig Point Val) :
    φ.«finally».denote n p O val = KleeneThreeChain.kSup {c | ∃ n' > n,
      KleeneThreeChain.kInf {d | ∃ n'' > n', φ.denote n'' p O val = d} = c} := by
  rw [finally_def, denote_sometime (by simp)]
  congr 1; ext c; simp [denote_forever hφ]

/-- Denotation of `recent φ`: supremum over all strict past stages `n' < n`. -/
theorem denote_recent {φ : Formula Sig Point Val} (hφ : φ.hasFreeFVar = false)
    (n : ℕ) (p : Point) (O : {O : Set Point // O ∈ Semitopology.nonemptyOpens Point})
    (val : Valuation Sig Point Val) :
    φ.recent.denote n p O val =
      KleeneThreeChain.kSup {c | ∃ n' < n, φ.denote n' p O val = c} := by
  rw [recent_def]
  have hpos : (yesterday (disj φ fvar)).IsPositive := by
    simp [isPositive_of_hasFreeFVar_eq_false hφ]
  apply le_antisymm
  · let F : CtxValuation Sig Point Val := fun n' p' O' val' ↦
      KleeneThreeChain.kSup {c | ∃ m < n', φ.denote m p' O' val' = c}
    refine denote_mu_le (κ := F) (fun n' p' O' val' ↦ ?_) n p O val
    cases n' with
    | zero => simp [F]
    | succ m =>
      rw [substFVar_yesterday, substFVar_disj, substFVar_fvar, denote_yesterday_succ, denote_disj,
        denote_ctxVal, denote_substFVar_of_hasFreeFVar_eq_false hφ]
      refine sup_le ?_ ?_
      · exact KleeneThreeChain.le_kSup ⟨m, Nat.lt_succ_self m, rfl⟩
      · refine KleeneThreeChain.kSup_le ?_
        rintro c ⟨k, hk, rfl⟩
        exact KleeneThreeChain.le_kSup ⟨k, Nat.lt_succ_of_lt hk, rfl⟩
  · refine KleeneThreeChain.kSup_le ?_
    rintro c ⟨m, hm, rfl⟩
    have step : ∀ n₀ m₀, m₀ < n₀ →
        φ.denote m₀ p O val ≤ (yesterday (disj φ fvar)).mu.denote n₀ p O val := by
      intro n₀
      induction n₀ with
      | zero => intro m₀ hm₀; exact absurd hm₀ (Nat.not_lt_zero _)
      | succ k ih =>
        intro m₀ hm₀
        rw [denote_mu_unfold hpos, substFVar_yesterday, substFVar_disj, substFVar_fvar,
          denote_yesterday_succ, denote_disj, denote_ctxVal,
          denote_substFVar_of_hasFreeFVar_eq_false hφ]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm₀ with hlt | rfl
        · exact (ih m₀ hlt).trans le_sup_right
        · exact le_sup_left
    exact step n m hm

/-- Denotation of `urecent φ`: supremum over all non-strict past stages `n' ≤ n`. -/
theorem denote_urecent {φ : Formula Sig Point Val} (hφ : φ.hasFreeFVar = false)
    (n : ℕ) (p : Point) (O : {O : Set Point // O ∈ Semitopology.nonemptyOpens Point})
    (val : Valuation Sig Point Val) :
    φ.urecent.denote n p O val =
      KleeneThreeChain.kSup {c | ∃ n' ≤ n, φ.denote n' p O val = c} := by
  rw [urecent_def]
  have hpos : (disj φ (yesterday fvar)).IsPositive := by
    simp [isPositive_of_hasFreeFVar_eq_false hφ]
  apply le_antisymm
  · let F : CtxValuation Sig Point Val := fun n' p' O' val' ↦
      KleeneThreeChain.kSup {c | ∃ m ≤ n', φ.denote m p' O' val' = c}
    refine denote_mu_le (κ := F) (fun n' p' O' val' ↦ ?_) n p O val
    rw [substFVar_disj, substFVar_yesterday, substFVar_fvar, denote_disj,
      denote_substFVar_of_hasFreeFVar_eq_false hφ]
    refine sup_le (KleeneThreeChain.le_kSup ⟨n', le_rfl, rfl⟩) ?_
    cases n' with
    | zero => simp only [denote_yesterday_zero]; exact bot_le
    | succ m =>
      rw [denote_yesterday_succ, denote_ctxVal]
      refine KleeneThreeChain.kSup_le ?_
      rintro c ⟨k, hk, rfl⟩
      exact KleeneThreeChain.le_kSup ⟨k, Nat.le_succ_of_le hk, rfl⟩
  · refine KleeneThreeChain.kSup_le ?_
    rintro c ⟨m, hm, rfl⟩
    have step : ∀ n₀ m₀, m₀ ≤ n₀ →
        φ.denote m₀ p O val ≤ (disj φ (yesterday fvar)).mu.denote n₀ p O val := by
      intro n₀
      induction n₀ with
      | zero =>
        intro m₀ hm₀
        obtain rfl : m₀ = 0 := Nat.le_zero.mp hm₀
        rw [denote_mu_unfold hpos, substFVar_disj, substFVar_yesterday, substFVar_fvar,
          denote_disj, denote_substFVar_of_hasFreeFVar_eq_false hφ]
        exact le_sup_left
      | succ k ih =>
        intro m₀ hm₀
        rw [denote_mu_unfold hpos, substFVar_disj, substFVar_yesterday, substFVar_fvar,
          denote_disj, denote_yesterday_succ, denote_ctxVal,
          denote_substFVar_of_hasFreeFVar_eq_false hφ]
        rcases Nat.lt_or_eq_of_le hm₀ with hlt | rfl
        · exact (ih m₀ (Nat.lt_succ_iff.mp hlt)).trans le_sup_right
        · exact le_sup_left
    exact step n m hm

private noncomputable def mruStep (a : VarSymb) (φ : Formula Sig Point Val) (v : Val) :
    CtxValuation Sig Point Val
  | 0, _, _, _ => .bot
  | m + 1, p, O, val =>
    by classical exact
      if (Formula.exists a φ).denote m p O val = .top then
        ((φ.substVarVal a v).denote m p O val).modT
      else mruStep a φ v m p O val

private theorem denote_mru_val_eq_mruStep {φ : Formula Sig Point Val}
    (hφ : φ.hasFreeFVar = false) (a : VarSymb) (v : Val) (n : ℕ) (p : Point)
    (O : {O : Set Point // O ∈ Semitopology.nonemptyOpens Point})
    (val : Valuation Sig Point Val) :
    (mru a φ (.val v)).denote n p O val = mruStep a φ v n p O val := by
  rw [mru_def]
  let body : Formula Sig Point Val :=
    yesterday (disj (modT (φ.substVarTerm a (.val v)))
      (conj (neg (modT (Formula.exists a φ))) fvar))
  have hpos : body.IsPositive := by
    simp [body, isPositive_of_hasFreeFVar_eq_false hφ, isNegative_of_hasFreeFVar_eq_false hφ,
      isPositive_substVarTerm]
  have hsub : ∀ (κ : CtxValuation Sig Point Val) n' p' O' val',
      (body.substFVar κ).denote n' p' O' val' =
        match n' with
        | 0 => .bot
        | m + 1 =>
          ((φ.substVarVal a v).denote m p' O' val').modT ⊔
            (((Formula.exists a φ).denote m p' O' val').modT.inv ⊓ κ m p' O' val') := by
    intro κ n' p' O' val'
    simp only [body, substFVar_yesterday, substFVar_disj, substFVar_modT, substFVar_conj,
      substFVar_neg, substFVar_fvar, denote_yesterday]
    cases n' with
    | zero => rfl
    | succ m =>
      have hφt : (φ.substVarTerm a (.val v)).hasFreeFVar = false := by
        simpa [hasFreeFVar_substVarTerm] using hφ
      have hφe : (Formula.exists a φ).hasFreeFVar = false := by
        simpa using hφ
      simp only [denote_disj, denote_modT, denote_conj, denote_neg, denote_ctxVal]
      rw [denote_substFVar_of_hasFreeFVar_eq_false hφt,
        denote_substFVar_of_hasFreeFVar_eq_false hφe]
  apply le_antisymm
  · refine denote_mu_le (κ := mruStep a φ v) (fun n' p' O' val' ↦ ?_) n p O val
    rw [hsub]
    cases n' with
    | zero => rfl
    | succ m =>
      dsimp only [mruStep]
      by_cases hex : (Formula.exists a φ).denote m p' O' val' = .top
      · simp only [hex, ↓reduceIte, KleeneThreeChain.modT_top, KleeneThreeChain.inv_top]
        exact max_le le_rfl ((min_le_left _ _).trans bot_le)
      · simp only [hex, ↓reduceIte]
        have hle : (φ.substVarVal a v).denote m p' O' val' ≤
            (Formula.exists a φ).denote m p' O' val' := by
          rw [denote_exists]; exact KleeneThreeChain.le_kSup ⟨v, rfl⟩
        have hne : (φ.substVarVal a v).denote m p' O' val' ≠ .top := by
          intro ht
          rw [ht] at hle
          exact hex (top_le_iff.mp hle)
        rw [(KleeneThreeChain.modT_eq_bot_iff _).mpr hne,
          (KleeneThreeChain.modT_eq_bot_iff _).mpr hex, KleeneThreeChain.inv_bot]
        exact max_le bot_le (min_le_right _ _)
  · have hle : ∀ n₀, mruStep a φ v n₀ p O val ≤ body.mu.denote n₀ p O val := by
      intro n₀
      induction n₀ with
      | zero => exact bot_le
      | succ m ih =>
        rw [denote_mu_unfold hpos, hsub]
        dsimp only [mruStep]
        by_cases hex : (Formula.exists a φ).denote m p O val = .top
        · simp only [hex, ↓reduceIte]; exact le_sup_left
        · simp only [hex, ↓reduceIte, (KleeneThreeChain.modT_eq_bot_iff _).mpr hex,
            KleeneThreeChain.inv_bot]
          exact (le_min le_top ih).trans (le_max_right _ _)
    exact hle n

/-- Every evaluation of `mru a φ (.val v)` is classical (`.top` or `.bot`). -/
@[simp] theorem isClassical_denote_mru_val {φ : Formula Sig Point Val}
    (hφ : φ.hasFreeFVar = false) (a : VarSymb) (v : Val) (n : ℕ) (p : Point)
    (O : {O : Set Point // O ∈ Semitopology.nonemptyOpens Point})
    (val : Valuation Sig Point Val) :
    PaperLib.KleeneThreeChain.IsBooleanVal ((mru a φ (.val v)).denote n p O val) := by
  rw [denote_mru_val_eq_mruStep hφ]
  induction n with
  | zero => exact PaperLib.KleeneThreeChain.isBooleanVal_bot
  | succ m ih =>
    dsimp only [mruStep]
    split_ifs
    · exact KleeneThreeChain.isClassical_modT _
    · exact ih

/-- If `∃ a, φ` never takes value `.top` strictly before stage `n`, then `mru a φ (.val v)`
evaluates to `.bot`. -/
theorem denote_mru_val_eq_bot {φ : Formula Sig Point Val} (hφ : φ.hasFreeFVar = false)
    (a : VarSymb) (v : Val) {n : ℕ} (p : Point)
    (O : {O : Set Point // O ∈ Semitopology.nonemptyOpens Point})
    (val : Valuation Sig Point Val)
    (h : ∀ n' < n, (Formula.exists a φ).denote n' p O val ≠ .top) :
    (mru a φ (.val v)).denote n p O val = .bot := by
  rw [denote_mru_val_eq_mruStep hφ]
  induction n with
  | zero => rfl
  | succ m ih =>
    dsimp only [mruStep]
    simp only [h m (Nat.lt_succ_self m), ↓reduceIte]
    exact ih fun n' hn' ↦ h n' (Nat.lt_succ_of_lt hn')

/-- If `m < n` is the latest stage strictly before `n` at which `∃ a, φ` takes value `.top`,
then `mru a φ (.val v)` evaluates to `((φ[a ↦ v]).denote m p O val).modT`. -/
theorem denote_mru_val_eq_modT_of_isMax {φ : Formula Sig Point Val}
    (hφ : φ.hasFreeFVar = false) (a : VarSymb) (v : Val) {n m : ℕ} (p : Point)
    (O : {O : Set Point // O ∈ Semitopology.nonemptyOpens Point})
    (val : Valuation Sig Point Val) (hmn : m < n)
    (hm : (Formula.exists a φ).denote m p O val = .top)
    (hmax : ∀ k, m < k → k < n → (Formula.exists a φ).denote k p O val ≠ .top) :
    (mru a φ (.val v)).denote n p O val = ((φ.substVarVal a v).denote m p O val).modT := by
  rw [denote_mru_val_eq_mruStep hφ]
  induction n with
  | zero => exact absurd hmn (Nat.not_lt_zero _)
  | succ j ih =>
    dsimp only [mruStep]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hmn with hlt | rfl
    · simp only [hmax j hlt (Nat.lt_succ_self j), ↓reduceIte]
      exact ih hlt fun k hmk hkj ↦ hmax k hmk (Nat.lt_succ_of_lt hkj)
    · simp only [hm, ↓reduceIte]

/-- Exact characterization of `(mru a φ (.val v)).denote n p O val = .top`. -/
theorem denote_mru_val_eq_top_iff {φ : Formula Sig Point Val} (hφ : φ.hasFreeFVar = false)
    (a : VarSymb) (v : Val) (n : ℕ) (p : Point)
    (O : {O : Set Point // O ∈ Semitopology.nonemptyOpens Point})
    (val : Valuation Sig Point Val) :
    (mru a φ (.val v)).denote n p O val = .top ↔
      ∃ m < n, (Formula.exists a φ).denote m p O val = .top ∧
        (∀ k, m < k → k < n → (Formula.exists a φ).denote k p O val ≠ .top) ∧
        (φ.substVarVal a v).denote m p O val = .top := by
  rw [denote_mru_val_eq_mruStep hφ]
  induction n with
  | zero => simp [mruStep]
  | succ j ih =>
    dsimp only [mruStep]
    by_cases hex : (Formula.exists a φ).denote j p O val = .top
    · simp only [hex, ↓reduceIte, KleeneThreeChain.modT_eq_top_iff]
      constructor
      · intro hv
        exact ⟨j, Nat.lt_succ_self j, hex, fun k hjk hkj ↦ absurd hjk (by omega), hv⟩
      · rintro ⟨m, hmj, _, hmax, hv⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hmj with hlt | rfl
        · exact absurd hex (hmax j hlt (Nat.lt_succ_self j))
        · exact hv
    · simp only [hex, ↓reduceIte, ih]
      constructor
      · rintro ⟨m, hmj, hm, hmax, hv⟩
        refine ⟨m, Nat.lt_succ_of_lt hmj, hm, fun k hmk hkj ↦ ?_, hv⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hkj with hlt | rfl
        · exact hmax k hmk hlt
        · exact hex
      · rintro ⟨m, hmj, hm, hmax, hv⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hmj with hlt | rfl
        · exact ⟨m, hlt, hm, fun k hmk hkj ↦ hmax k hmk (Nat.lt_succ_of_lt hkj), hv⟩
        · exact absurd hm hex

/-- Denotation of `affineExists a φ`. -/
theorem denote_affineExists : (affineExists a φ).denote n p O val =
    KleeneThreeChain.kInf (Set.range fun v₁ : Val ↦
      KleeneThreeChain.kInf (Set.range fun v₂ : Val ↦
        ((φ.substVarVal a v₁).denote n p O val ⊓ (φ.substVarVal a v₂).denote n p O val).weakImp
          (by classical exact if v₁ = v₂ then .top else .bot))) := by
  rw [affineExists_def]; dsimp only
  set a' := freshVar (insert a φ.allVars)
  have ha'_notMem : a' ∉ insert a φ.allVars := notMem_freshVar _
  have ha'_all : a' ∉ φ.allVars := fun h ↦ ha'_notMem (Finset.mem_insert_of_mem h)
  have hne : a ≠ a' := fun h ↦ ha'_notMem (h ▸ Finset.mem_insert_self a φ.allVars)
  have h1 : a ∉ (φ.substVarTerm a (.var a')).freeVars :=
    notMem_freeVars_substVarTerm_var hne ha'_all
  have h2 : ∀ v₁ : Val, a' ∉ (φ.substVarVal a v₁).freeVars := fun v₁ hmem ↦
    ha'_all (freeVars_subset_allVars _ (Finset.erase_subset _ _ (by simpa using hmem)))
  simp only [denote_all, substVarVal_all, hne.symm, ↓reduceIte,
    substVarVal_weakImp, substVarVal_conj, substVarVal_eq, Term.substVar_var,
    denote_weakImp, denote_conj, substVarVal_eq_self_of_notMem h1,
    substVarTerm_substVarVal_fresh ha'_all]
  congr 1; ext c; simp only [Set.mem_range]
  constructor <;> rintro ⟨v₁, rfl⟩ <;> refine ⟨v₁, ?_⟩ <;>
    (congr 1; ext d; simp only [Set.mem_range];
      constructor <;> rintro ⟨v₂, rfl⟩ <;> refine ⟨v₂, ?_⟩ <;>
        simp [substVarVal_eq_self_of_notMem (h2 v₁)])

/-- Tolerant truth of `affineExists a φ` characterizes having at most one value making `φ[a ↦ v]`
evaluate to `.top`. -/
theorem denote_affineExists_mem_tolerantSet_iff :
    (affineExists a φ).denote n p O val ∈ PaperLib.KleeneThreeChain.tolerantSet ↔
      ∀ v₁ v₂ : Val, (φ.substVarVal a v₁).denote n p O val = .top →
        (φ.substVarVal a v₂).denote n p O val = .top → v₁ = v₂ := by
  have hmin : ∀ x y : KleeneThreeChain, x ⊓ y = .top ↔ x = .top ∧ y = .top := by
    intro x y; cases x <;> cases y <;> decide
  rw [denote_affineExists]
  simp only [KleeneThreeChain.kInf_mem_tolerantSet_iff, Set.mem_range, forall_exists_index,
    forall_apply_eq_imp_iff, KleeneThreeChain.weakImp_mem_tolerantSet_iff,
    PaperLib.KleeneThreeChain.mem_strictSet_iff, hmin]
  constructor
  · intro h v₁ v₂ hv₁ hv₂
    have hres := h v₁ v₂ ⟨hv₁, hv₂⟩
    rw [PaperLib.KleeneThreeChain.mem_tolerantSet_iff] at hres
    classical split_ifs at hres with hEq
    · exact hEq
    · exact absurd rfl hres
  · rintro h v₁ v₂ ⟨hv₁, hv₂⟩
    classical
    simp only [h v₁ v₂ hv₁ hv₂, ↓reduceIte]
    rw [PaperLib.KleeneThreeChain.mem_tolerantSet_iff]
    decide

/-- Tolerant truth of `uniqueExists a φ` holds iff some value makes `φ[a ↦ v]` tolerantly valid
and at most one value makes it `.top`. -/
theorem denote_uniqueExists_mem_tolerantSet_iff :
    (uniqueExists a φ).denote n p O val ∈ PaperLib.KleeneThreeChain.tolerantSet ↔
      (∃ v : Val, (φ.substVarVal a v).denote n p O val ∈ PaperLib.KleeneThreeChain.tolerantSet) ∧
        (∀ v₁ v₂ : Val, (φ.substVarVal a v₁).denote n p O val = .top →
          (φ.substVarVal a v₂).denote n p O val = .top → v₁ = v₂) := by
  rw [uniqueExists_def, denote_conj, KleeneThreeChain.inf_mem_tolerantSet_iff, denote_exists,
    KleeneThreeChain.kSup_mem_tolerantSet_iff, denote_affineExists_mem_tolerantSet_iff]
  simp only [Set.mem_range, exists_exists_eq_and]

@[simp] theorem denote_pointwisePred : φ.pointwisePred.denote n p O val =
    KleeneThreeChain.kInf (Set.range
      fun O' : {O : Set Point // O ∈ Semitopology.nonemptyOpens Point} ↦
        KleeneThreeChain.kInf ((fun p' ↦
          (KleeneThreeChain.kSup (Set.range fun O'' ↦ φ.denote n p' O'' val)).literalEq
            (KleeneThreeChain.kInf (Set.range fun O'' ↦ φ.denote n p' O'' val))) '' O'.1)) := by
  simp [pointwisePred_def, denote_everyoneAll]

@[simp] theorem denote_correct :
    φ.correct.denote n p O val = (φ.denote n p O val).modTF := by
  simp [correct_def]

@[simp] theorem denote_unaryPred_val (v : Val) :
    (unaryPred P hP (.val v) : Formula Sig Point Val).denote n p O val =
      val P n p (fun _ ↦ v) := by
  simp [unaryPred_def]

theorem denote_correctUnary :
    (correctUnary P hP : Formula Sig Point Val).denote n p O val =
      KleeneThreeChain.kInf (Set.range fun v : Val ↦ (val P n p (fun _ ↦ v)).modTF) := by
  simp [correctUnary_def]

end DerivedDenotations

section ValidityAndTheories

variable {Sig : Signature.{u}} {Sig₁ : Signature.{u₁}} {Sig₂ : Signature.{u₂}}
  {Point : Type v} [Semitopology Point] {Val : Type w}

/-- Context validity `n, p, O, val ⊨ φ`: the denotation of `φ` lies in
`PaperLib.KleeneThreeChain.tolerantSet` (`{.top, .mid}`). -/
def ValidIn (n : ℕ) (p : Point) (O : {O : Set Point // O ∈ Semitopology.nonemptyOpens Point})
    (val : Valuation Sig Point Val) (φ : Formula Sig Point Val) : Prop :=
  φ.denote n p O val ∈ PaperLib.KleeneThreeChain.tolerantSet

/-- Point-stage validity `n, p, val ⊨ φ`: valid at all nonempty opens `O`. -/
def ValidAtPoint (n : ℕ) (p : Point) (val : Valuation Sig Point Val)
    (φ : Formula Sig Point Val) : Prop :=
  ∀ O, ValidIn n p O val φ

/-- Stage validity `n, val ⊨ φ`: valid at all points `p` and nonempty opens `O`. -/
def ValidAtStage (n : ℕ) (val : Valuation Sig Point Val) (φ : Formula Sig Point Val) : Prop :=
  ∀ p O, ValidIn n p O val φ

/-- Valuation validity `val ⊨ φ`: valid at all stages `n`, points `p`, and nonempty opens `O`. -/
def ValidInVal (val : Valuation Sig Point Val) (φ : Formula Sig Point Val) : Prop :=
  ∀ n p O, ValidIn n p O val φ

/-- Universal validity `⊨ φ`: valid in every context `(n, p, O, val)`. -/
def Valid (φ : Formula Sig Point Val) : Prop :=
  ∀ n p O val, ValidIn n p O val φ

/-- Satisfaction of a set of axioms `Θ` by a valuation `val` (`val ⊨ Θ`). -/
def ModelsTheory (val : Valuation Sig Point Val) (Θ : Set (Formula Sig Point Val)) : Prop :=
  ∀ θ ∈ Θ, ValidInVal val θ

/-- Semantic consequence `Θ ⊨ φ`. -/
def Entails (Θ : Set (Formula Sig Point Val)) (φ : Formula Sig Point Val) : Prop :=
  ∀ val : Valuation Sig Point Val, ModelsTheory val Θ → ValidInVal val φ

/-- Extensional equivalence of formulas across all contexts. -/
def ExtEquiv (φ ψ : Formula Sig Point Val) : Prop :=
  ∀ n p O val, φ.denote n p O val = ψ.denote n p O val

/-- Pointwiseness of a formula at stage `n` and valuation `val`. -/
def IsPointwiseAt (n : ℕ) (val : Valuation Sig Point Val) (φ : Formula Sig Point Val) : Prop :=
  ∀ p O O', φ.denote n p O val = φ.denote n p O' val

/-- Absolute pointwiseness of a formula across all stages and valuations. -/
def IsPointwiseIn (φ : Formula Sig Point Val) : Prop :=
  ∀ n val, IsPointwiseAt n val φ

/-- Open-quantified denotation of `φ` at stage `n`, point `p`, and valuation `val`. -/
noncomputable def pointwiseDenote (n : ℕ) (p : Point) (val : Valuation Sig Point Val)
    (φ : Formula Sig Point Val) : KleeneThreeChain :=
  KleeneThreeChain.kInf (Set.range fun O ↦ φ.denote n p O val)

/-- Synchronization of `finally φ` at stage `n` in valuation `val`: `n, val ⊨ forever φ`. -/
def IsSynchronousAt (n : ℕ) (val : Valuation Sig Point Val) (φ : Formula Sig Point Val) : Prop :=
  ValidAtStage n val φ.forever

section ValidityUnfolding

variable (n : ℕ) (p : Point) (O : {O : Set Point // O ∈ Semitopology.nonemptyOpens Point})
  (val : Valuation Sig Point Val) (φ ψ : Formula Sig Point Val)
  (Θ : Set (Formula Sig Point Val))

lemma validIn_def :
    ValidIn n p O val φ = (φ.denote n p O val ∈ PaperLib.KleeneThreeChain.tolerantSet) := by
  rw [ValidIn]

theorem validIn_iff :
    ValidIn n p O val φ ↔ φ.denote n p O val = .top ∨ φ.denote n p O val = .mid := by
  rw [validIn_def]
  exact PaperLib.KleeneThreeChain.mem_tolerantSet_iff_eq _

theorem validIn_iff_ne_bot : ValidIn n p O val φ ↔ φ.denote n p O val ≠ .bot := by
  rw [validIn_def]
  exact PaperLib.KleeneThreeChain.mem_tolerantSet_iff _

lemma validAtPoint_def : ValidAtPoint n p val φ = ∀ O, ValidIn n p O val φ := by rw [ValidAtPoint]

lemma validAtStage_def : ValidAtStage n val φ = ∀ p O, ValidIn n p O val φ := by rw [ValidAtStage]

lemma validInVal_def : ValidInVal val φ = ∀ n p O, ValidIn n p O val φ := by rw [ValidInVal]

lemma valid_def : Valid φ = ∀ n p O val, ValidIn n p O val φ := by rw [Valid]

lemma modelsTheory_def : ModelsTheory val Θ = ∀ θ ∈ Θ, ValidInVal val θ := by rw [ModelsTheory]

lemma entails_def : Entails Θ φ = ∀ val, ModelsTheory val Θ → ValidInVal val φ := by rw [Entails]

lemma extEquiv_def : ExtEquiv φ ψ = ∀ n p O val, φ.denote n p O val = ψ.denote n p O val := by
  rw [ExtEquiv]

lemma isPointwiseAt_def :
    IsPointwiseAt n val φ = ∀ p O O', φ.denote n p O val = φ.denote n p O' val := by
  rw [IsPointwiseAt]

lemma isPointwiseIn_def : IsPointwiseIn φ = ∀ n val, IsPointwiseAt n val φ := by rw [IsPointwiseIn]

lemma pointwiseDenote_def :
    pointwiseDenote n p val φ = KleeneThreeChain.kInf (Set.range fun O ↦ φ.denote n p O val) := by
  rw [pointwiseDenote]

lemma isSynchronousAt_def : IsSynchronousAt n val φ = ValidAtStage n val φ.forever := by
  rw [IsSynchronousAt]

@[simp] theorem validIn_tvT : ValidIn n p O val (tvT : Formula Sig Point Val) := by
  simp [validIn_def]

@[simp] theorem validIn_tvB : ValidIn n p O val (tvB : Formula Sig Point Val) := by
  simp [validIn_def]

@[simp] theorem not_validIn_tvF : ¬ ValidIn n p O val (tvF : Formula Sig Point Val) := by
  simp [validIn_def]

@[simp] theorem validIn_modT_iff : ValidIn n p O val φ.modT ↔ φ.denote n p O val = .top := by
  rw [validIn_def, denote_modT, KleeneThreeChain.modT_mem_tolerantSet_iff]

@[simp] theorem validIn_modF_iff : ValidIn n p O val φ.modF ↔ φ.denote n p O val = .bot := by
  rw [validIn_def, denote_modF, KleeneThreeChain.modF_mem_tolerantSet_iff]

@[simp] theorem validIn_modB_iff : ValidIn n p O val φ.modB ↔ φ.denote n p O val = .mid := by
  rw [validIn_def, denote_modB, KleeneThreeChain.modB_mem_tolerantSet_iff]

@[simp] theorem validIn_modTB_iff : ValidIn n p O val φ.modTB ↔ ValidIn n p O val φ := by
  rw [validIn_def, denote_modTB, KleeneThreeChain.modTB_mem_tolerantSet_iff, validIn_def]

@[simp] theorem validIn_modTF_iff :
    ValidIn n p O val φ.modTF ↔ PaperLib.KleeneThreeChain.IsBooleanVal (φ.denote n p O val) := by
  rw [validIn_def, denote_modTF, KleeneThreeChain.modTF_mem_tolerantSet_iff_isClassical]

@[simp] theorem validIn_disj_iff :
    ValidIn n p O val (φ.disj ψ) ↔ ValidIn n p O val φ ∨ ValidIn n p O val ψ := by
  simp only [validIn_def, denote_disj, KleeneThreeChain.sup_mem_tolerantSet_iff]

@[simp] theorem validIn_conj_iff :
    ValidIn n p O val (φ.conj ψ) ↔ ValidIn n p O val φ ∧ ValidIn n p O val ψ := by
  simp only [validIn_def, denote_conj, KleeneThreeChain.inf_mem_tolerantSet_iff]

/-- Weak modus ponens at a context. -/
@[simp] theorem validIn_weakImp_iff :
    ValidIn n p O val (φ.weakImp ψ) ↔ (ValidIn n p O val φ.modT → ValidIn n p O val ψ) := by
  simp only [validIn_def, denote_weakImp, KleeneThreeChain.weakImp_mem_tolerantSet_iff,
    PaperLib.KleeneThreeChain.mem_strictSet_iff, denote_modT,
    KleeneThreeChain.modT_mem_tolerantSet_iff]

/-- Strong modus ponens at a context. -/
@[simp] theorem validIn_strongImp_iff :
    ValidIn n p O val (φ.strongImp ψ) ↔
      (ValidIn n p O val φ.modT → ValidIn n p O val ψ.modT) := by
  simp only [validIn_def, denote_strongImp, KleeneThreeChain.strongImp_mem_tolerantSet_iff,
    PaperLib.KleeneThreeChain.mem_strictSet_iff, denote_modT,
    KleeneThreeChain.modT_mem_tolerantSet_iff]

@[simp] theorem validIn_literalEq_iff :
    ValidIn n p O val (φ.literalEq ψ) ↔ φ.denote n p O val = ψ.denote n p O val := by
  rw [validIn_def, denote_literalEq, KleeneThreeChain.literalEq_mem_tolerantSet_iff]

@[simp] theorem validIn_tomorrow_iff :
    ValidIn n p O val φ.tomorrow ↔ ValidIn (n + 1) p O val φ := by
  simp [validIn_def]

@[simp] theorem not_validIn_yesterday_zero : ¬ ValidIn 0 p O val φ.yesterday := by
  simp [validIn_def]

@[simp] theorem validIn_yesterday_succ_iff (m : ℕ) :
    ValidIn (m + 1) p O val φ.yesterday ↔ ValidIn m p O val φ := by
  simp [validIn_def]

@[simp] theorem validIn_someone_iff :
    ValidIn n p O val φ.someone ↔ ∃ p' ∈ O.1, ValidIn n p' O val φ := by
  simp only [validIn_def, denote_someone, KleeneThreeChain.kSup_mem_tolerantSet_iff,
    Set.mem_image]
  exact ⟨fun ⟨_, ⟨p', hp', rfl⟩, h⟩ ↦ ⟨p', hp', h⟩,
    fun ⟨p', hp', h⟩ ↦ ⟨_, ⟨p', hp', rfl⟩, h⟩⟩

@[simp] theorem validIn_everyone_iff :
    ValidIn n p O val φ.everyone ↔ ∀ p' ∈ O.1, ValidIn n p' O val φ := by
  simp only [validIn_def, denote_everyone, KleeneThreeChain.kInf_mem_tolerantSet_iff,
    Set.mem_image]
  exact ⟨fun h p' hp' ↦ h _ ⟨p', hp', rfl⟩, fun h _ ⟨p', hp', heq⟩ ↦ heq ▸ h p' hp'⟩

@[simp] theorem validIn_quorum_iff :
    ValidIn n p O val φ.quorum ↔ ∃ O', ValidIn n p O' val φ := by
  simp only [validIn_def, denote_quorum, KleeneThreeChain.kSup_mem_tolerantSet_iff,
    Set.mem_range]
  exact ⟨fun ⟨_, ⟨O', rfl⟩, h⟩ ↦ ⟨O', h⟩, fun ⟨O', h⟩ ↦ ⟨_, ⟨O', rfl⟩, h⟩⟩

@[simp] theorem validIn_coquorum_iff :
    ValidIn n p O val φ.coquorum ↔ ∀ O', ValidIn n p O' val φ := by
  simp only [validIn_def, denote_coquorum, KleeneThreeChain.kInf_mem_tolerantSet_iff,
    Set.mem_range]
  exact ⟨fun h O' ↦ h _ ⟨O', rfl⟩, fun h _ ⟨O', heq⟩ ↦ heq ▸ h O'⟩

@[simp] theorem validIn_exists_iff (a : VarSymb) :
    ValidIn n p O val (Formula.exists a φ) ↔ ∃ v : Val, ValidIn n p O val (φ.substVarVal a v) := by
  simp only [validIn_def, denote_exists, KleeneThreeChain.kSup_mem_tolerantSet_iff,
    Set.mem_range]
  exact ⟨fun ⟨_, ⟨v, rfl⟩, h⟩ ↦ ⟨v, h⟩, fun ⟨v, h⟩ ↦ ⟨_, ⟨v, rfl⟩, h⟩⟩

@[simp] theorem validIn_all_iff (a : VarSymb) :
    ValidIn n p O val (all a φ) ↔ ∀ v : Val, ValidIn n p O val (φ.substVarVal a v) := by
  simp only [validIn_def, denote_all, KleeneThreeChain.kInf_mem_tolerantSet_iff, Set.mem_range]
  exact ⟨fun h v ↦ h _ ⟨v, rfl⟩, fun h _ ⟨v, heq⟩ ↦ heq ▸ h v⟩

@[simp] theorem validIn_sometime_iff {n : ℕ} {p : Point}
    {O : {O : Set Point // O ∈ Semitopology.nonemptyOpens Point}}
    {val : Valuation Sig Point Val} {φ : Formula Sig Point Val} (hφ : φ.hasFreeFVar = false) :
    ValidIn n p O val φ.sometime ↔ ∃ n' > n, ValidIn n' p O val φ := by
  simp only [validIn_def, denote_sometime hφ, KleeneThreeChain.kSup_mem_tolerantSet_iff,
    Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, ⟨n', hn', rfl⟩, h⟩ ↦ ⟨n', hn', h⟩,
    fun ⟨n', hn', h⟩ ↦ ⟨_, ⟨n', hn', rfl⟩, h⟩⟩

@[simp] theorem validIn_forever_iff {n : ℕ} {p : Point}
    {O : {O : Set Point // O ∈ Semitopology.nonemptyOpens Point}}
    {val : Valuation Sig Point Val} {φ : Formula Sig Point Val} (hφ : φ.hasFreeFVar = false) :
    ValidIn n p O val φ.forever ↔ ∀ n' > n, ValidIn n' p O val φ := by
  simp only [validIn_def, denote_forever hφ, KleeneThreeChain.kInf_mem_tolerantSet_iff,
    Set.mem_ofPred_eq]
  exact ⟨fun h n' hn' ↦ h _ ⟨n', hn', rfl⟩, fun h _ ⟨n', hn', heq⟩ ↦ heq ▸ h n' hn'⟩

@[simp] theorem validIn_infinitely_iff {n : ℕ} {p : Point}
    {O : {O : Set Point // O ∈ Semitopology.nonemptyOpens Point}}
    {val : Valuation Sig Point Val} {φ : Formula Sig Point Val} (hφ : φ.hasFreeFVar = false) :
    ValidIn n p O val φ.infinitely ↔ ∀ n' > n, ∃ n'' > n', ValidIn n'' p O val φ := by
  have hs : φ.sometime.hasFreeFVar = false := hasFreeFVar_sometime φ
  rw [infinitely_def, validIn_forever_iff hs]
  refine forall₂_congr fun n' _ ↦ validIn_sometime_iff hφ

@[simp] theorem validIn_finally_iff {n : ℕ} {p : Point}
    {O : {O : Set Point // O ∈ Semitopology.nonemptyOpens Point}}
    {val : Valuation Sig Point Val} {φ : Formula Sig Point Val} (hφ : φ.hasFreeFVar = false) :
    ValidIn n p O val φ.«finally» ↔ ∃ n' > n, ∀ n'' > n', ValidIn n'' p O val φ := by
  have hf : φ.forever.hasFreeFVar = false := hasFreeFVar_forever φ
  rw [finally_def, validIn_sometime_iff hf]
  refine exists_congr fun n' ↦ and_congr_right fun _ ↦ validIn_forever_iff hφ

@[simp] theorem validIn_recent_iff {n : ℕ} {p : Point}
    {O : {O : Set Point // O ∈ Semitopology.nonemptyOpens Point}}
    {val : Valuation Sig Point Val} {φ : Formula Sig Point Val} (hφ : φ.hasFreeFVar = false) :
    ValidIn n p O val φ.recent ↔ ∃ n' < n, ValidIn n' p O val φ := by
  simp only [validIn_def, denote_recent hφ, KleeneThreeChain.kSup_mem_tolerantSet_iff,
    Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, ⟨n', hn', rfl⟩, h⟩ ↦ ⟨n', hn', h⟩,
    fun ⟨n', hn', h⟩ ↦ ⟨_, ⟨n', hn', rfl⟩, h⟩⟩

@[simp] theorem validIn_urecent_iff {n : ℕ} {p : Point}
    {O : {O : Set Point // O ∈ Semitopology.nonemptyOpens Point}}
    {val : Valuation Sig Point Val} {φ : Formula Sig Point Val} (hφ : φ.hasFreeFVar = false) :
    ValidIn n p O val φ.urecent ↔ ∃ n' ≤ n, ValidIn n' p O val φ := by
  simp only [validIn_def, denote_urecent hφ, KleeneThreeChain.kSup_mem_tolerantSet_iff,
    Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, ⟨n', hn', rfl⟩, h⟩ ↦ ⟨n', hn', h⟩,
    fun ⟨n', hn', h⟩ ↦ ⟨_, ⟨n', hn', rfl⟩, h⟩⟩

@[simp] theorem validIn_map (h : Signature.Hom Sig₁ Sig₂) (φ : Formula Sig₁ Point Val)
    (n : ℕ) (p : Point) (O : {O : Set Point // O ∈ Semitopology.nonemptyOpens Point})
    (val : Valuation Sig₂ Point Val) :
    ValidIn n p O val (φ.map h) ↔ ValidIn n p O (Valuation.pullback h val) φ := by
  simp [validIn_def]

/-- Signature pushforward preserves and reflects theory models and semantic entailment. -/
theorem entails_map (h : Signature.Hom Sig₁ Sig₂) {Θ₁ : Set (Formula Sig₁ Point Val)}
    {Θ₂ : Set (Formula Sig₂ Point Val)} {φ : Formula Sig₁ Point Val}
    (hΘ : ∀ θ ∈ Θ₁, θ.map h ∈ Θ₂) (hent : Entails Θ₁ φ) :
    Entails Θ₂ (φ.map h) := by
  intro val hval₂ n p O
  rw [validIn_map]
  refine hent (Valuation.pullback h val) ?_ n p O
  intro θ hθ n' p' O'
  rw [← validIn_map h]
  exact hval₂ (θ.map h) (hΘ θ hθ) n' p' O'

end ValidityUnfolding

end ValidityAndTheories

end Formula

end CoalitionLogic
