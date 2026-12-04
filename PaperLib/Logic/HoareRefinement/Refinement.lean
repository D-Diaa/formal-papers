module

public import PaperLib.Logic.HoareRefinement.GuardedCommand

/-!
# Correctness-by-Construction Refinement Calculus and Block Contracts

Formalizes the eight classic Correctness-by-Construction (CbC) refinement rules (Skip, Assignment,
Composition, Selection, Repetition, Weaken Precondition, Strengthen Postcondition, and Method Call)
together with the CbC-Block refinement rules (Block-Introduction and Block-Instantiation),
recursive block expansion, complete derivation trees, soundness theorems, an intended-domain
derivation witness over integer variable states, and a loop-variant sharpness counterexample.

## Main declarations

- `HoareRefinement.Wp.conj`: conjunction preservation for total-correctness weakest
  preconditions across all GCL statements.
- `HoareRefinement.hoareValid_skip_iff`, `HoareRefinement.hoareValid_assign_iff`,
  `HoareRefinement.hoareValid_varAssign_iff`, `HoareRefinement.hoareValid_seq_iff`,
  `HoareRefinement.hoareValid_cond_iff`, `HoareRefinement.hoareValid_loop_of_invariant`,
  `HoareRefinement.hoareValid_loop_iff_of_det`, `HoareRefinement.hoareValid_weakenPre`,
  `HoareRefinement.hoareValid_strengthenPost`, `HoareRefinement.hoareValid_call_iff`,
  `HoareRefinement.ProcSpec`, `HoareRefinement.hoareValid_procCall_iff`: soundness and exact
  characterization theorems for all eight classic CbC refinement rules.
- `HoareRefinement.hoareValid_block_iff`, `HoareRefinement.hoareValid_of_blockIntro`,
  `HoareRefinement.hoareValid_of_blockIntro_unary`, `HoareRefinement.hoareValid_of_blockInst`,
  `HoareRefinement.hoareValid_of_blockInst_unary`: soundness of Block-Introduction and
  Block-Instantiation.
- `HoareRefinement.Stmt.BlocksSatisfy`, `HoareRefinement.Stmt.substBlock`,
  `HoareRefinement.Stmt.substBlock_sound`, `HoareRefinement.Stmt.expandBlocks`,
  `HoareRefinement.Stmt.expandBlocks_isConcrete`, `HoareRefinement.Stmt.expandBlocks_sound`:
  occurrence-scoped recursive block instantiation and expansion soundness.
- `HoareRefinement.CbCDerivation`, `HoareRefinement.CbCDerivation.isConcrete`,
  `HoareRefinement.CbCDerivation.sound`, `HoareRefinement.CbCDerivation.diamond`:
  inductive stepwise CbC and CbC-Block derivation trees and end-to-end correctness by
  construction.
- `HoareRefinement.intSwapDerivation_sound`, `HoareRefinement.not_loop_valid_without_variant`:
  concrete intended-domain derivation over `String → Int` and loop-variant sharpness counterexample.
-/

@[expose] public section

namespace HoareRefinement

universe u v w

section ConjunctionAndDeterministicLoops

private theorem loopWp_conj {State : Type u} {step : (State → Prop) →o (State → Prop)}
    (hconj : ∀ (R₁ R₂ : State → Prop) (σ : State),
      step R₁ σ → step R₂ σ → step (fun σ' ↦ R₁ σ' ∧ R₂ σ') σ)
    {G P Q : State → Prop} {σ : State}
    (hp : LoopWp step G P σ) (hq : LoopWp step G Q σ) :
    LoopWp step G (fun σ' ↦ P σ' ∧ Q σ') σ := by
  refine LoopWp.ind
    (Inv := fun s ↦ LoopWp step G Q s → LoopWp step G (fun σ' ↦ P σ' ∧ Q σ') s)
    ?_ ?_ σ hp hq
  · intro s hnG hpσ hqs
    rw [loopWp_iff] at hqs
    rcases hqs with ⟨_, hqσ⟩ | ⟨hG, _⟩
    · exact LoopWp.done hnG ⟨hpσ, hqσ⟩
    · exact False.elim (hnG hG)
  · intro s hG hpStep hqs
    rw [loopWp_iff] at hqs
    rcases hqs with ⟨hnG, _⟩ | ⟨_, hqStep⟩
    · exact False.elim (hnG hG)
    · refine LoopWp.step hG ?_
      have hboth := hconj _ _ s hpStep hqStep
      exact step.monotone (fun σ' ⟨h₁, h₂⟩ ↦ h₁ h₂) s hboth

/-- Weakest precondition `Wp env S` distributes over conjunction of postconditions. -/
theorem Wp.conj {State : Type u} (env : String → MethodSpec State) (S : Stmt State)
    {P Q : State → Prop} {σ : State} (hp : Wp env S P σ) (hq : Wp env S Q σ) :
    Wp env S (fun σ' ↦ P σ' ∧ Q σ') σ := by
  induction S using Stmt.recOn' generalizing P Q σ with
  | hole => exact False.elim hp
  | skip => exact ⟨hp, hq⟩
  | assign f => exact ⟨hp, hq⟩
  | seq S₁ S₂ ih₁ ih₂ =>
      have hboth := ih₁ hp hq
      exact Wp.mono env S₁ (fun σ' ⟨h₁, h₂⟩ ↦ ih₂ h₁ h₂) σ hboth
  | cond branches ih =>
      rw [wp_cond] at hp hq ⊢
      refine ⟨hp.1, fun b hb hgb ↦ ih b hb (hp.2 b hb hgb) (hq.2 b hb hgb)⟩
  | loop I V G body ih =>
      exact loopWp_conj (fun R₁ R₂ σ' h₁ h₂ ↦ ih h₁ h₂) hp hq
  | block name P' Q' =>
      exact ⟨hp.1, fun σ' hq' ↦ ⟨hp.2 σ' hq', hq.2 σ' hq'⟩⟩
  | call m =>
      exact ⟨hp.1, fun σ' hm ↦ ⟨hp.2 σ' hm, hq.2 σ' hm⟩⟩

end ConjunctionAndDeterministicLoops

section ClassicRules

variable {State : Type u} (env : String → MethodSpec State)

/-- **Skip rule**: `{P} skip {Q}` holds if and only if `P` implies `Q` everywhere. -/
theorem hoareValid_skip_iff (P Q : State → Prop) :
    HoareValid env P .skip Q ↔ ∀ σ, P σ → Q σ :=
  Iff.rfl

/-- **Assignment rule**: `{P} assign f {Q}` holds if and only if `P σ` implies `Q (f σ)`. -/
theorem hoareValid_assign_iff (P : State → Prop) (f : State → State) (Q : State → Prop) :
    HoareValid env P (.assign f) Q ↔ ∀ σ, P σ → Q (f σ) :=
  Iff.rfl

/-- **Variable-assignment rule**: `{P} x := E {Q}` holds on variable-valuation states
`Var → Val` if and only if `P σ` implies `Q[x := E] σ`. -/
theorem hoareValid_varAssign_iff {Var : Type u} {Val : Type v} [DecidableEq Var]
    (env' : String → MethodSpec (Var → Val)) (P : (Var → Val) → Prop)
    (x : Var) (E : (Var → Val) → Val) (Q : (Var → Val) → Prop) :
    HoareValid env' P (Stmt.varAssign x E) Q ↔
      ∀ σ, P σ → Q (fun y ↦ if y = x then E σ else σ y) :=
  Iff.rfl

/-- **Composition rule**: `{P} S₁ ; S₂ {Q}` holds if and only if there exists an intermediate
assertion `M` such that `{P} S₁ {M}` and `{M} S₂ {Q}` hold. -/
theorem hoareValid_seq_iff (P : State → Prop) (S₁ S₂ : Stmt State) (Q : State → Prop) :
    HoareValid env P (.seq S₁ S₂) Q ↔
      ∃ M : State → Prop, HoareValid env P S₁ M ∧ HoareValid env M S₂ Q := by
  constructor
  · intro h
    exact ⟨Wp env S₂ Q, h, fun _ hm ↦ hm⟩
  · rintro ⟨M, h₁, h₂⟩ σ hp
    exact Wp.mono env S₁ h₂ σ (h₁ σ hp)

/-- **Selection rule**: `{P} if G₁ → S₁ elseif ... Gₙ → Sₙ fi {Q}` holds if and only if `P`
implies the disjunction of all guards `Gᵢ` and every guarded branch `{P ∧ Gᵢ} Sᵢ {Q}` holds. -/
theorem hoareValid_cond_iff (P : State → Prop)
    (branches : List ((State → Prop) × Stmt State)) (Q : State → Prop) :
    HoareValid env P (.cond branches) Q ↔
      (∀ σ, P σ → ∃ b ∈ branches, b.1 σ) ∧
      (∀ b ∈ branches, HoareValid env (fun σ ↦ P σ ∧ b.1 σ) b.2 Q) := by
  simp only [hoareValid_iff, wp_cond]
  constructor
  · intro h
    exact ⟨fun σ hp ↦ (h σ hp).1, fun b hb σ ⟨hp, hgb⟩ ↦ (h σ hp).2 b hb hgb⟩
  · rintro ⟨hex, hall⟩ σ hp
    exact ⟨hex σ hp, fun b hb hgb ↦ hall b hb σ ⟨hp, hgb⟩⟩

private theorem loopWp_of_invariant {step : (State → Prop) →o (State → Prop)}
    {I Q : State → Prop} {V : State → Int} {G : State → Prop}
    (hexit : ∀ σ, I σ ∧ ¬ G σ → Q σ)
    (hvar : ∀ V₀ : Int, ∀ σ, I σ ∧ G σ ∧ V σ = V₀ →
      step (fun σ' ↦ I σ' ∧ 0 ≤ V σ' ∧ V σ' < V₀) σ) :
    ∀ (n : ℕ) (σ : State), I σ → (G σ → (V σ).toNat ≤ n) → LoopWp step G Q σ := by
  intro n
  induction n with
  | zero =>
      intro σ hI hle
      by_cases hG : G σ
      · refine LoopWp.step hG ?_
        have hstep := hvar (V σ) σ ⟨hI, hG, rfl⟩
        refine step.monotone ?_ σ hstep
        intro σ' ⟨hI', h0, hlt⟩
        have hzero : (V σ).toNat = 0 := Nat.eq_zero_of_le_zero (hle hG)
        omega
      · exact LoopWp.done hG (hexit σ ⟨hI, hG⟩)
  | succ k ih =>
      intro σ hI hle
      by_cases hG : G σ
      · refine LoopWp.step hG ?_
        have hstep := hvar (V σ) σ ⟨hI, hG, rfl⟩
        refine step.monotone ?_ σ hstep
        intro σ' ⟨hI', h0, hlt⟩
        refine ih σ' hI' ?_
        intro _
        have hle' : (V σ).toNat ≤ k + 1 := hle hG
        omega
      · exact LoopWp.done hG (hexit σ ⟨hI, hG⟩)

/-- **Repetition rule (soundness)**: `{P} do [I, V] G → S od {Q}` holds whenever `P` implies
invariant `I`, `I ∧ ¬G` implies `Q`, `{I ∧ G} S {I}` holds, and `{I ∧ G ∧ V = V₀} S {0 ≤ V < V₀}`
holds for every integer `V₀`. -/
theorem hoareValid_loop_of_invariant (P I : State → Prop) (V : State → Int) (G : State → Prop)
    (body : Stmt State) (Q : State → Prop)
    (hinit : ∀ σ, P σ → I σ)
    (hexit : ∀ σ, I σ ∧ ¬ G σ → Q σ)
    (hinv : HoareValid env (fun σ ↦ I σ ∧ G σ) body I)
    (hvar : ∀ V₀ : Int, HoareValid env (fun σ ↦ I σ ∧ G σ ∧ V σ = V₀) body
      (fun σ ↦ 0 ≤ V σ ∧ V σ < V₀)) :
    HoareValid env P (.loop I V G body) Q := by
  intro σ hp
  refine loopWp_of_invariant hexit ?_ (V σ).toNat σ (hinit σ hp) (fun _ ↦ le_rfl)
  intro V₀ σ' ⟨hI', hG', hV'⟩
  exact Wp.conj env body (hinv σ' ⟨hI', hG'⟩) (hvar V₀ σ' ⟨hI', hG', hV'⟩)

private inductive DetLoopSteps {State : Type u} (env : String → MethodSpec State)
    (G : State → Prop) (body : Stmt State) (Q : State → Prop) : ℕ → State → Prop where
  | done {σ : State} : ¬ G σ → Q σ → DetLoopSteps env G body Q 0 σ
  | step {n : ℕ} {σ₀ σ₁ : State} :
      G σ₀ → BigStep env body σ₀ σ₁ → DetLoopSteps env G body Q n σ₁ →
        DetLoopSteps env G body Q (n + 1) σ₀

private theorem bigStep_det {State : Type u} (env : String → MethodSpec State) :
    ∀ (S : Stmt State), S.IsStructDet env →
      ∀ {σ σ₁ σ₂ : State}, BigStep env S σ σ₁ → BigStep env S σ σ₂ → σ₁ = σ₂ := by
  intro S
  induction S using Stmt.recOn' with
  | hole =>
      intro hdet
      exact False.elim hdet
  | skip =>
      intro _ σ σ₁ σ₂ ha hb
      cases ha
      cases hb
      rfl
  | assign f =>
      intro _ σ σ₁ σ₂ ha hb
      cases ha
      cases hb
      rfl
  | seq S₁ S₂ ih₁ ih₂ =>
      intro hdet σ σ₁ σ₂ ha hb
      cases ha with
      | seq ha₁ ha₂ =>
          cases hb with
          | seq hb₁ hb₂ =>
              have heq := ih₁ hdet.1 ha₁ hb₁
              exact ih₂ hdet.2 (heq ▸ ha₂) hb₂
  | cond branches ih =>
      intro hdet σ σ₁ σ₂ ha hb
      rw [Stmt.isStructDet_cond] at hdet
      cases ha with
      | cond hba hga hsa =>
          cases hb with
          | cond hbb hgb hsb =>
              have hbeq : _ = _ := hdet.1 _ hba _ hbb σ hga hgb
              subst hbeq
              exact ih _ hba (hdet.2 _ hba) hsa hsb
  | loop I V G body ih =>
      intro hdet σ σ₁ σ₂ ha hb
      generalize hS : Stmt.loop I V G body = S' at ha
      induction ha generalizing σ₂ with
      | skip => cases hS
      | assign => cases hS
      | seq => cases hS
      | cond => cases hS
      | call => cases hS
      | loopFalse hnG =>
          cases hS
          cases hb with
          | loopFalse _ => rfl
          | loopTrue hG _ _ => exact False.elim (hnG hG)
      | loopTrue hG ha₁ _ _ ihLoop =>
          cases hS
          cases hb with
          | loopFalse hnG => exact False.elim (hnG hG)
          | loopTrue _ hb₁ hb₂ =>
              have heq := ih hdet ha₁ hb₁
              exact ihLoop (heq ▸ hb₂) rfl
  | block _ _ _ =>
      intro hdet
      exact False.elim hdet
  | call m =>
      intro hdet σ σ₁ σ₂ ha hb
      cases ha with
      | call hprea hexa =>
          cases hb with
          | call _ hexb =>
              exact hdet σ σ₁ σ₂ (((env m).sound σ hprea).2 σ₁ hexa)
                (((env m).sound σ hprea).2 σ₂ hexb)

private theorem detLoopSteps_unique {State : Type u} (env : String → MethodSpec State)
    {G : State → Prop} {body : Stmt State} {Q : State → Prop}
    (hdet : body.IsStructDet env) {n₁ n₂ : ℕ} {σ : State}
    (h₁ : DetLoopSteps env G body Q n₁ σ) (h₂ : DetLoopSteps env G body Q n₂ σ) :
    n₁ = n₂ := by
  induction h₁ generalizing n₂ with
  | done hnG _ =>
      cases h₂ with
      | done _ _ => rfl
      | step hG _ _ => exact False.elim (hnG hG)
  | step hG hs₁ _ ih =>
      cases h₂ with
      | done hnG _ => exact False.elim (hnG hG)
      | step _ hs₂ hrest₂ =>
          have heq := bigStep_det env body hdet hs₁ hs₂
          exact congrArg Nat.succ (ih (heq ▸ hrest₂))

private theorem exists_detLoopSteps_of_loopWp {State : Type u} (env : String → MethodSpec State)
    {G : State → Prop} {body : Stmt State} {Q : State → Prop} (hconc : body.IsConcrete) {σ : State}
    (h : LoopWp (WpHom env body) G Q σ) : ∃ n : ℕ, DetLoopSteps env G body Q n σ := by
  refine LoopWp.ind (Inv := fun s ↦ ∃ n : ℕ, DetLoopSteps env G body Q n s) ?_ ?_ σ h
  · intro s hnG hq
    exact ⟨0, DetLoopSteps.done hnG hq⟩
  · intro s hG hbody
    rcases (wp_sound_bigStep env body hconc _ s hbody).1 with ⟨σ₁, hs₁, n, hsteps⟩
    exact ⟨n + 1, DetLoopSteps.step hG hs₁ hsteps⟩

/-- **Repetition rule (full characterization for structurally deterministic concrete loop
bodies)**: when `body` is concrete and structurally deterministic, `{P} do [I₀, V₀] G → body od
{Q}` holds if and only if there exist an invariant `I` and an integer variant `V` satisfying all
four repetition side conditions. -/
theorem hoareValid_loop_iff_of_det (P I₀ : State → Prop) (V₀ : State → Int) (G : State → Prop)
    (body : Stmt State) (Q : State → Prop)
    (hconc : body.IsConcrete) (hdet : body.IsStructDet env) :
    HoareValid env P (.loop I₀ V₀ G body) Q ↔
      ∃ (I : State → Prop) (V : State → Int),
        (∀ σ, P σ → I σ) ∧
        (∀ σ, I σ ∧ ¬ G σ → Q σ) ∧
        HoareValid env (fun σ ↦ I σ ∧ G σ) body I ∧
        (∀ v : Int, HoareValid env (fun σ ↦ I σ ∧ G σ ∧ V σ = v) body
          (fun σ ↦ I σ ∧ 0 ≤ V σ ∧ V σ < v)) := by
  classical
  constructor
  · intro hvalid
    let I : State → Prop := fun σ ↦ LoopWp (WpHom env body) G Q σ
    let V : State → Int := fun σ ↦
      if h : ∃ n : ℕ, DetLoopSteps env G body Q n σ then (h.choose : Int) else 0
    refine ⟨I, V, hvalid, ?_, ?_, ?_⟩
    · intro σ ⟨hI, hnG⟩
      dsimp only [I] at hI
      rw [loopWp_iff] at hI
      rcases hI with ⟨_, hq⟩ | ⟨hG, _⟩
      · exact hq
      · exact False.elim (hnG hG)
    · intro σ ⟨hI, hG⟩
      dsimp only [I] at hI
      rw [loopWp_iff] at hI
      rcases hI with ⟨hnG, _⟩ | ⟨_, hbody⟩
      · exact False.elim (hnG hG)
      · exact hbody
    · intro v σ ⟨hI, hG, hVv⟩
      have hex : ∃ n : ℕ, DetLoopSteps env G body Q n σ :=
        exists_detLoopSteps_of_loopWp env hconc hI
      rcases hex with ⟨n, hspec⟩
      have hex₀ : ∃ m : ℕ, DetLoopSteps env G body Q m σ := ⟨n, hspec⟩
      have hfind : hex₀.choose = n := detLoopSteps_unique env hdet hex₀.choose_spec hspec
      cases hspec with
      | done hnG _ => exact False.elim (hnG hG)
      | step _ hs₁ hrest =>
          dsimp only [I] at hI
          rw [loopWp_iff] at hI
          rcases hI with ⟨hnG, _⟩ | ⟨_, hbody⟩
          · exact False.elim (hnG hG)
          · have hI₁ : I _ := (wp_sound_bigStep env body hconc I σ hbody).2 _ hs₁
            have hex' : ∃ m : ℕ, DetLoopSteps env G body Q m _ := ⟨_, hrest⟩
            have hfind' : hex'.choose = _ :=
              detLoopSteps_unique env hdet hex'.choose_spec hrest
            have hVσ : V σ = (hex₀.choose : Int) := dite_eq_left hex₀
            have hVσ₁ : V _ = (hex'.choose : Int) := dite_eq_left hex'
            refine wp_of_bigStep_of_det env body hconc hdet hs₁ ⟨hI₁, ?_, ?_⟩
            · rw [hVσ₁]
              exact Int.natCast_nonneg _
            · rw [← hVv, hVσ, hVσ₁, hfind, hfind']
              omega
  · rintro ⟨I, V, hinit, hexit, hinv, hvar⟩
    exact hoareValid_loop_of_invariant env P I V G body Q hinit hexit hinv
      (fun v σ h ↦ Wp.mono env body (fun _ ⟨_, h0, hlt⟩ ↦ ⟨h0, hlt⟩) σ (hvar v σ h))

/-- **Weaken-precondition rule**: strengthening the precondition (replacing `P'` by a stronger `P`
with `P ⟹ P'`) preserves Hoare validity. -/
theorem hoareValid_weakenPre (P P' : State → Prop) (S : Stmt State) (Q : State → Prop)
    (himp : ∀ σ, P σ → P' σ) (hvalid : HoareValid env P' S Q) :
    HoareValid env P S Q :=
  fun σ hp ↦ hvalid σ (himp σ hp)

/-- **Strengthen-postcondition rule**: weakening the postcondition (replacing `Q'` by a weaker `Q`
with `Q' ⟹ Q`) preserves Hoare validity. -/
theorem hoareValid_strengthenPost (P : State → Prop) (S : Stmt State) (Q' Q : State → Prop)
    (himp : ∀ σ, Q' σ → Q σ) (hvalid : HoareValid env P S Q') :
    HoareValid env P S Q :=
  fun σ hp ↦ Wp.mono env S himp σ (hvalid σ hp)

/-- **Method-call rule**: `{P} call m {Q}` holds if and only if `P` implies the callee's
precondition `(env m).pre` and `(env m).post` implies `Q`. -/
theorem hoareValid_call_iff (P : State → Prop) (m : String) (Q : State → Prop) :
    HoareValid env P (.call m) Q ↔
      (∀ σ, P σ → (env m).pre σ) ∧ (∀ σ₀ σ₁, P σ₀ → (env m).post σ₀ σ₁ → Q σ₁) := by
  simp only [hoareValid_iff, wp_call]
  constructor
  · intro h
    exact ⟨fun σ hp ↦ (h σ hp).1, fun σ₀ σ₁ hp hpost ↦ (h σ₀ hp).2 σ₁ hpost⟩
  · rintro ⟨hpre, hpost⟩ σ hp
    exact ⟨hpre σ hp, fun σ₁ hmpost ↦ hpost σ σ₁ hp hmpost⟩

/-- Procedure specification `(P', Q')` over explicit input arguments `Args` and result `Res`. -/
structure ProcSpec (Args : Type v) (Res : Type w) where
  /-- Procedure precondition on input arguments `a : Args`. -/
  pre : Args → Prop
  /-- Procedure postcondition relating input arguments `a : Args` and return value `r : Res`. -/
  post : Args → Res → Prop
  /-- Operational evaluation relation of the procedure. -/
  exec : Args → Res → Prop
  /-- Every execution on valid arguments terminates and satisfies `post`. -/
  sound : ∀ a, pre a → (∃ r, exec a r) ∧ ∀ r, exec a r → post a r

/-- Lifts a parameterized procedure specification `ProcSpec Args Res` into a state-level
`MethodSpec State` given an argument extractor `args : State → Args` (`[pᵢ \ aᵢ]`) and a result
writeback `writeRet : State → Res → State` (`[old(pᵢ) \ old(aᵢ), r \ b]`). -/
def ProcSpec.toMethodSpec {Args : Type v} {Res : Type w} (proc : ProcSpec Args Res)
    (args : State → Args) (writeRet : State → Res → State) : MethodSpec State where
  pre := fun σ ↦ proc.pre (args σ)
  post := fun σ₀ σ₁ ↦ ∃ r, proc.post (args σ₀) r ∧ σ₁ = writeRet σ₀ r
  exec := fun σ₀ σ₁ ↦ ∃ r, proc.exec (args σ₀) r ∧ σ₁ = writeRet σ₀ r
  sound := by
    intro σ₀ hpre
    rcases proc.sound (args σ₀) hpre with ⟨⟨r, hex⟩, hpost⟩
    refine ⟨⟨writeRet σ₀ r, r, hex, rfl⟩, ?_⟩
    rintro σ₁ ⟨r', hex', rfl⟩
    exact ⟨r', hpost r' hex', rfl⟩

/-- **Parameterized method-call refinement rule**: calling `m` adapted by `args` and `writeRet`
satisfies `{P} call m {Q}` if and only if `P` implies `P'[pᵢ \ aᵢ]` and
`Q'[old(pᵢ) \ old(aᵢ), r \ b]` implies `Q`. -/
theorem hoareValid_procCall_iff {Args : Type v} {Res : Type w}
    (proc : ProcSpec Args Res) (args : State → Args) (writeRet : State → Res → State)
    (m : String) (hm : env m = proc.toMethodSpec args writeRet)
    (P Q : State → Prop) :
    HoareValid env P (.call m) Q ↔
      (∀ σ, P σ → proc.pre (args σ)) ∧
      (∀ σ₀ r, P σ₀ → proc.post (args σ₀) r → Q (writeRet σ₀ r)) := by
  rw [hoareValid_call_iff, hm]
  simp only [ProcSpec.toMethodSpec]
  constructor
  · rintro ⟨hpre, hpost⟩
    exact ⟨hpre, fun σ₀ r hp hr ↦ hpost σ₀ (writeRet σ₀ r) hp ⟨r, hr, rfl⟩⟩
  · rintro ⟨hpre, hpost⟩
    refine ⟨hpre, ?_⟩
    rintro σ₀ σ₁ hp ⟨r, hr, rfl⟩
    exact hpost σ₀ r hp hr

end ClassicRules

section BlockRulesAndExpansion

variable {State : Type u} (env : String → MethodSpec State)

/-- Characterization of `{P} Block B {Q}`: a named block with precondition `P'` and relational
postcondition `Q' : State → State → Prop` satisfies `{P} Block B {Q}` if and only if `P` implies
`P'` and, from every initial state `σ₀` satisfying `P`, `Q' σ₀` implies `Q`. -/
theorem hoareValid_block_iff (P : State → Prop) (name : String) (P' : State → Prop)
    (Q' : State → State → Prop) (Q : State → Prop) :
    HoareValid env P (.block name P' Q') Q ↔
      (∀ σ, P σ → P' σ) ∧ ∀ σ₀, P σ₀ → ∀ σ₁, Q' σ₀ σ₁ → Q σ₁ := by
  simp only [hoareValid_iff, wp_block]
  constructor
  · intro h
    exact ⟨fun σ hp ↦ (h σ hp).1, fun σ₀ hp₀ σ₁ hq' ↦ (h σ₀ hp₀).2 σ₁ hq'⟩
  · rintro ⟨hpre, hpost⟩ σ hp
    exact ⟨hpre σ hp, hpost σ hp⟩

/-- **Block-Introduction rule (relational contract)**: `{P} S {Q}` is refinable to
`{P'} Block B {Q'}` whenever `P ⟹ P'` and `P σ₀ → Q' σ₀ σ₁ → Q σ₁`. -/
theorem hoareValid_of_blockIntro (P P' : State → Prop) (Q' : State → State → Prop)
    (Q : State → Prop) (name : String)
    (hpre : ∀ σ, P σ → P' σ) (hpost : ∀ σ₀ σ₁, P σ₀ → Q' σ₀ σ₁ → Q σ₁) :
    HoareValid env P (.block name P' Q') Q :=
  fun σ hp ↦ ⟨hpre σ hp, fun σ₁ ↦ hpost σ σ₁ hp⟩

/-- **Block-Introduction rule (single-state postcondition)**: `{P} S {Q}` is refinable to
`{P'} Block B {Q'}` whenever `P` implies `P'` and `Q'` implies `Q`. -/
theorem hoareValid_of_blockIntro_unary (P P' Q' Q : State → Prop) (name : String)
    (hpre : ∀ σ, P σ → P' σ) (hpost : ∀ σ, Q' σ → Q σ) :
    HoareValid env P (.block name P' (fun _ ↦ Q')) Q :=
  fun σ hp ↦ ⟨hpre σ hp, hpost⟩

/-- **Block-Instantiation rule (relational contract)**: if `body` satisfies
`{fun σ ↦ σ = σ₀ ∧ P' σ} body {Q' σ₀}` for every initial state `σ₀`, then replacing `Block B` with
`body` preserves `{P} · {Q}`. -/
theorem hoareValid_of_blockInst (P P' : State → Prop) (Q' : State → State → Prop)
    (Q : State → Prop) (name : String) (body : Stmt State)
    (hinst : ∀ σ₀, HoareValid env (fun σ ↦ σ = σ₀ ∧ P' σ) body (Q' σ₀))
    (href : HoareValid env P (.block name P' Q') Q) :
    HoareValid env P body Q := by
  intro σ hp
  rcases href σ hp with ⟨hp', hpost⟩
  exact Wp.mono env body hpost σ (hinst σ σ ⟨rfl, hp'⟩)

/-- **Block-Instantiation rule (single-state postcondition)**: if statement `body` satisfies
`{P'} body {Q'}`, then replacing `Block B` with `body` preserves `{P} · {Q}`. -/
theorem hoareValid_of_blockInst_unary (P P' Q' Q : State → Prop) (name : String)
    (body : Stmt State)
    (hinst : HoareValid env P' body Q')
    (href : HoareValid env P (.block name P' (fun _ ↦ Q')) Q) :
    HoareValid env P body Q := by
  intro σ hp
  rcases href σ hp with ⟨hp', hpost⟩
  exact Wp.mono env body hpost σ (hinst σ hp')

mutual
  /-- Universal quantification over all named blocks `(name, P', Q')` occurring inside a
  statement `S`. -/
  def Stmt.BlocksSatisfy {State : Type u}
      (R : String → (State → Prop) → (State → State → Prop) → Prop) : Stmt State → Prop
    | .hole => True
    | .skip => True
    | .assign _ => True
    | .seq S₁ S₂ => S₁.BlocksSatisfy R ∧ S₂.BlocksSatisfy R
    | .cond branches => Stmt.branchesBlocksSatisfy R branches
    | .loop _ _ _ body => body.BlocksSatisfy R
    | .block name P' Q' => R name P' Q'
    | .call _ => True

  /-- Auxiliary block-satisfaction predicate over guarded selection branch lists. -/
  def Stmt.branchesBlocksSatisfy {State : Type u}
      (R : String → (State → Prop) → (State → State → Prop) → Prop) :
      List ((State → Prop) × Stmt State) → Prop
    | [] => True
    | (_, s) :: bs => s.BlocksSatisfy R ∧ Stmt.branchesBlocksSatisfy R bs
end

omit env in
@[simp, grind =]
theorem Stmt.branchesBlocksSatisfy_iff
    (R : String → (State → Prop) → (State → State → Prop) → Prop)
    (branches : List ((State → Prop) × Stmt State)) :
    Stmt.branchesBlocksSatisfy R branches ↔ ∀ b ∈ branches, b.2.BlocksSatisfy R := by
  induction branches with
  | nil => simp [Stmt.branchesBlocksSatisfy]
  | cons b bs ih =>
      rcases b with ⟨g, s⟩
      simp [Stmt.branchesBlocksSatisfy, ih]

omit env in
@[simp, grind =]
theorem Stmt.blocksSatisfy_hole
    (R : String → (State → Prop) → (State → State → Prop) → Prop) :
    (Stmt.hole : Stmt State).BlocksSatisfy R ↔ True :=
  Iff.rfl

omit env in
@[simp, grind =]
theorem Stmt.blocksSatisfy_skip
    (R : String → (State → Prop) → (State → State → Prop) → Prop) :
    (Stmt.skip : Stmt State).BlocksSatisfy R ↔ True :=
  Iff.rfl

omit env in
@[simp, grind =]
theorem Stmt.blocksSatisfy_assign
    (R : String → (State → Prop) → (State → State → Prop) → Prop) (f : State → State) :
    (Stmt.assign f).BlocksSatisfy R ↔ True :=
  Iff.rfl

omit env in
@[simp, grind =]
theorem Stmt.blocksSatisfy_seq
    (R : String → (State → Prop) → (State → State → Prop) → Prop) (S₁ S₂ : Stmt State) :
    (Stmt.seq S₁ S₂).BlocksSatisfy R ↔ S₁.BlocksSatisfy R ∧ S₂.BlocksSatisfy R :=
  Iff.rfl

omit env in
@[simp, grind =]
theorem Stmt.blocksSatisfy_cond
    (R : String → (State → Prop) → (State → State → Prop) → Prop)
    (branches : List ((State → Prop) × Stmt State)) :
    (Stmt.cond branches).BlocksSatisfy R ↔ ∀ b ∈ branches, b.2.BlocksSatisfy R :=
  Stmt.branchesBlocksSatisfy_iff R branches

omit env in
@[simp, grind =]
theorem Stmt.blocksSatisfy_loop
    (R : String → (State → Prop) → (State → State → Prop) → Prop)
    (I : State → Prop) (V : State → Int) (G : State → Prop) (body : Stmt State) :
    (Stmt.loop I V G body).BlocksSatisfy R ↔ body.BlocksSatisfy R :=
  Iff.rfl

omit env in
@[simp, grind =]
theorem Stmt.blocksSatisfy_block
    (R : String → (State → Prop) → (State → State → Prop) → Prop)
    (name : String) (P' : State → Prop) (Q' : State → State → Prop) :
    (Stmt.block name P' Q').BlocksSatisfy R ↔ R name P' Q' :=
  Iff.rfl

omit env in
@[simp, grind =]
theorem Stmt.blocksSatisfy_call
    (R : String → (State → Prop) → (State → State → Prop) → Prop) (m : String) :
    (Stmt.call m : Stmt State).BlocksSatisfy R ↔ True :=
  Iff.rfl

mutual
  /-- Recursively instantiates every named block in `S` using a block-implementation table
  `impls : String → (State → Prop) → (State → State → Prop) → Stmt State`. -/
  def Stmt.expandBlocks
      (impls : String → (State → Prop) → (State → State → Prop) → Stmt State) :
      Stmt State → Stmt State
    | .hole => .hole
    | .skip => .skip
    | .assign f => .assign f
    | .seq S₁ S₂ => .seq (S₁.expandBlocks impls) (S₂.expandBlocks impls)
    | .cond branches => .cond (Stmt.branchesExpandBlocks impls branches)
    | .loop I V G body => .loop I V G (body.expandBlocks impls)
    | .block name P' Q' => impls name P' Q'
    | .call m => .call m

  /-- Auxiliary recursive block-expansion helper over guarded selection branch lists. -/
  def Stmt.branchesExpandBlocks
      (impls : String → (State → Prop) → (State → State → Prop) → Stmt State) :
      List ((State → Prop) × Stmt State) → List ((State → Prop) × Stmt State)
    | [] => []
    | (g, s) :: bs => (g, s.expandBlocks impls) :: Stmt.branchesExpandBlocks impls bs
end

omit env in
private theorem Stmt.branchesExpandBlocks_eq
    (impls : String → (State → Prop) → (State → State → Prop) → Stmt State)
    (branches : List ((State → Prop) × Stmt State)) :
    Stmt.branchesExpandBlocks impls branches =
      branches.map fun b ↦ (b.1, b.2.expandBlocks impls) := by
  induction branches with
  | nil => rfl
  | cons b bs ih =>
      rcases b with ⟨g, s⟩
      simp [Stmt.branchesExpandBlocks, ih]

@[simp, grind =]
theorem Stmt.expandBlocks_hole
    (impls : String → (State → Prop) → (State → State → Prop) → Stmt State) :
    (Stmt.hole : Stmt State).expandBlocks impls = .hole :=
  rfl

@[simp, grind =]
theorem Stmt.expandBlocks_skip
    (impls : String → (State → Prop) → (State → State → Prop) → Stmt State) :
    (Stmt.skip : Stmt State).expandBlocks impls = .skip :=
  rfl

@[simp, grind =]
theorem Stmt.expandBlocks_assign
    (impls : String → (State → Prop) → (State → State → Prop) → Stmt State) (f : State → State) :
    (Stmt.assign f).expandBlocks impls = .assign f :=
  rfl

@[simp, grind =]
theorem Stmt.expandBlocks_seq
    (impls : String → (State → Prop) → (State → State → Prop) → Stmt State)
    (S₁ S₂ : Stmt State) :
    (Stmt.seq S₁ S₂).expandBlocks impls =
      .seq (S₁.expandBlocks impls) (S₂.expandBlocks impls) :=
  rfl

omit env in
@[simp, grind =]
theorem Stmt.expandBlocks_cond
    (impls : String → (State → Prop) → (State → State → Prop) → Stmt State)
    (branches : List ((State → Prop) × Stmt State)) :
    (Stmt.cond branches).expandBlocks impls =
      .cond (branches.map fun b ↦ (b.1, b.2.expandBlocks impls)) :=
  congrArg Stmt.cond (Stmt.branchesExpandBlocks_eq impls branches)

@[simp, grind =]
theorem Stmt.expandBlocks_loop
    (impls : String → (State → Prop) → (State → State → Prop) → Stmt State)
    (I : State → Prop) (V : State → Int) (G : State → Prop) (body : Stmt State) :
    (Stmt.loop I V G body).expandBlocks impls =
      .loop I V G (body.expandBlocks impls) :=
  rfl

@[simp, grind =]
theorem Stmt.expandBlocks_block
    (impls : String → (State → Prop) → (State → State → Prop) → Stmt State)
    (name : String) (P' : State → Prop) (Q' : State → State → Prop) :
    (Stmt.block name P' Q').expandBlocks impls = impls name P' Q' :=
  rfl

@[simp, grind =]
theorem Stmt.expandBlocks_call
    (impls : String → (State → Prop) → (State → State → Prop) → Stmt State) (m : String) :
    (Stmt.call m : Stmt State).expandBlocks impls = .call m :=
  rfl

/-- Expanding all blocks of a hole-free statement `S` whose occurring blocks map to concrete
implementations produces a concrete statement. -/
theorem Stmt.expandBlocks_isConcrete
    (impls : String → (State → Prop) → (State → State → Prop) → Stmt State)
    {S : Stmt State} (hhf : S.IsHoleFree)
    (hconcImpls : S.BlocksSatisfy fun name P' Q' ↦ (impls name P' Q').IsConcrete) :
    (S.expandBlocks impls).IsConcrete := by
  induction S using Stmt.recOn' with
  | hole => exact False.elim hhf
  | skip => trivial
  | assign _ => trivial
  | seq S₁ S₂ ih₁ ih₂ => exact ⟨ih₁ hhf.1 hconcImpls.1, ih₂ hhf.2 hconcImpls.2⟩
  | cond branches ih =>
      rw [Stmt.isHoleFree_cond] at hhf
      rw [Stmt.blocksSatisfy_cond] at hconcImpls
      rw [Stmt.expandBlocks_cond, Stmt.isConcrete_cond]
      rintro ⟨g, S'⟩ hmem
      rcases List.mem_map.1 hmem with ⟨b, hb, hbeq⟩
      cases hbeq
      exact ih b hb (hhf b hb) (hconcImpls b hb)
  | loop I V G body ih => exact ih hhf hconcImpls
  | block name P' Q' => exact hconcImpls
  | call _ => trivial

/-- **Soundness of recursive block expansion**: if every block `(name, P', Q')` occurring in `S`
maps to an implementation `impls name P' Q'` satisfying `{fun σ ↦ σ = σ₀ ∧ P' σ} · {Q' σ₀}` for
all initial states `σ₀`, then `{P} S {Q}` implies `{P} S.expandBlocks impls {Q}`. -/
theorem Stmt.expandBlocks_sound
    (impls : String → (State → Prop) → (State → State → Prop) → Stmt State)
    {S : Stmt State} {P Q : State → Prop}
    (himpls : S.BlocksSatisfy fun name P' Q' ↦
      ∀ σ₀, HoareValid env (fun σ ↦ σ = σ₀ ∧ P' σ) (impls name P' Q') (Q' σ₀))
    (hS : HoareValid env P S Q) :
    HoareValid env P (S.expandBlocks impls) Q := by
  have hwp : ∀ (T : Stmt State) (R : State → Prop) (σ : State),
      T.BlocksSatisfy (fun name P' Q' ↦
        ∀ σ₀, HoareValid env (fun s ↦ s = σ₀ ∧ P' s) (impls name P' Q') (Q' σ₀)) →
      Wp env T R σ → Wp env (T.expandBlocks impls) R σ := by
    intro T
    induction T using Stmt.recOn' with
    | hole => intro R σ _ h; exact False.elim h
    | skip => intro R σ _ h; exact h
    | assign f => intro R σ _ h; exact h
    | seq T₁ T₂ ih₁ ih₂ =>
        intro R σ hsat h
        exact ih₁ (Wp env (T₂.expandBlocks impls) R) σ hsat.1
          (Wp.mono env T₁ (fun σ' ↦ ih₂ R σ' hsat.2) σ h)
    | cond branches ih =>
        intro R σ hsat h
        rw [Stmt.blocksSatisfy_cond] at hsat
        rw [wp_cond] at h
        rw [Stmt.expandBlocks_cond, wp_cond]
        rcases h with ⟨⟨b, hb, hgb⟩, hall⟩
        refine ⟨⟨(b.1, b.2.expandBlocks impls), List.mem_map.2 ⟨b, hb, rfl⟩, hgb⟩, ?_⟩
        rintro ⟨g, T'⟩ hmem hg
        rcases List.mem_map.1 hmem with ⟨b', hb', hbeq⟩
        cases hbeq
        exact ih b' hb' R σ (hsat b' hb') (hall b' hb' hg)
    | loop I V G body ih =>
        intro R σ hsat h
        rw [wp_loop] at h
        rw [Stmt.expandBlocks_loop, wp_loop]
        exact LoopWp.mono (fun R' σ' hbody ↦ ih R' σ' hsat hbody) (fun _ hr ↦ hr) h
    | block name P' Q' =>
        intro R σ hsat ⟨hp', hpost⟩
        exact Wp.mono env (impls name P' Q') hpost σ (hsat σ σ ⟨rfl, hp'⟩)
    | call m => intro R σ _ h; exact h
  exact fun σ hp ↦ hwp S Q σ himpls (hS σ hp)

/-- Substitutes a named block `target` with `impl` throughout a statement `S`. -/
def Stmt.substBlock (S : Stmt State) (target : String) (impl : Stmt State) : Stmt State :=
  S.expandBlocks (fun name P' Q' ↦ if name = target then impl else .block name P' Q')

@[simp, grind =]
theorem Stmt.substBlock_hole (target : String) (impl : Stmt State) :
    (Stmt.hole : Stmt State).substBlock target impl = .hole :=
  rfl

@[simp, grind =]
theorem Stmt.substBlock_skip (target : String) (impl : Stmt State) :
    (Stmt.skip : Stmt State).substBlock target impl = .skip :=
  rfl

@[simp, grind =]
theorem Stmt.substBlock_assign (target : String) (impl : Stmt State) (f : State → State) :
    (Stmt.assign f).substBlock target impl = .assign f :=
  rfl

@[simp, grind =]
theorem Stmt.substBlock_seq (target : String) (impl S₁ S₂ : Stmt State) :
    (Stmt.seq S₁ S₂).substBlock target impl =
      .seq (S₁.substBlock target impl) (S₂.substBlock target impl) :=
  rfl

omit env in
@[simp, grind =]
theorem Stmt.substBlock_cond (target : String) (impl : Stmt State)
    (branches : List ((State → Prop) × Stmt State)) :
    (Stmt.cond branches).substBlock target impl =
      .cond (branches.map fun b ↦ (b.1, b.2.substBlock target impl)) :=
  Stmt.expandBlocks_cond
    (fun name P' Q' ↦ if name = target then impl else .block name P' Q') branches

@[simp, grind =]
theorem Stmt.substBlock_loop (target : String) (impl : Stmt State)
    (I : State → Prop) (V : State → Int) (G : State → Prop) (body : Stmt State) :
    (Stmt.loop I V G body).substBlock target impl =
      .loop I V G (body.substBlock target impl) :=
  rfl

@[simp, grind =]
theorem Stmt.substBlock_block (target : String) (impl : Stmt State)
    (name : String) (P' : State → Prop) (Q' : State → State → Prop) :
    (Stmt.block name P' Q').substBlock target impl =
      if name = target then impl else .block name P' Q' :=
  rfl

@[simp, grind =]
theorem Stmt.substBlock_call (target : String) (impl : Stmt State) (m : String) :
    (Stmt.call m : Stmt State).substBlock target impl = .call m :=
  rfl

/-- **Soundness of single-block instantiation**: if `impl` satisfies
`{fun σ ↦ σ = σ₀ ∧ P' σ} impl {Q' σ₀}` for every occurrence of `target` with contract `(P', Q')`
in `S`, then substituting `impl` for `target` throughout `S` preserves `{P} S {Q}`. -/
theorem Stmt.substBlock_sound (S : Stmt State) (target : String) (impl : Stmt State)
    (P Q : State → Prop)
    (himpl : S.BlocksSatisfy fun name P' Q' ↦
      name = target → ∀ σ₀, HoareValid env (fun σ ↦ σ = σ₀ ∧ P' σ) impl (Q' σ₀))
    (hS : HoareValid env P S Q) :
    HoareValid env P (S.substBlock target impl) Q := by
  refine Stmt.expandBlocks_sound env
    (fun name P' Q' ↦ if name = target then impl else .block name P' Q') ?_ hS
  have hmono : ∀ (T : Stmt State),
      T.BlocksSatisfy (fun name P' Q' ↦
        name = target → ∀ σ₀, HoareValid env (fun σ ↦ σ = σ₀ ∧ P' σ) impl (Q' σ₀)) →
      T.BlocksSatisfy (fun name P' Q' ↦
        ∀ σ₀, HoareValid env (fun σ ↦ σ = σ₀ ∧ P' σ)
          (if name = target then impl else .block name P' Q') (Q' σ₀)) := by
    intro T
    induction T using Stmt.recOn' with
    | hole => intro _; trivial
    | skip => intro _; trivial
    | assign _ => intro _; trivial
    | seq T₁ T₂ ih₁ ih₂ => exact fun ⟨h₁, h₂⟩ ↦ ⟨ih₁ h₁, ih₂ h₂⟩
    | cond branches ih =>
        intro hcond
        rw [Stmt.blocksSatisfy_cond] at hcond ⊢
        exact fun b hb ↦ ih b hb (hcond b hb)
    | loop _ _ _ _ ih => exact ih
    | block name P' Q' =>
        intro hblk σ₀ σ ⟨hσ, hp'⟩
        by_cases hname : name = target
        · simp only [hname, ↓reduceIte]
          exact hblk hname σ₀ σ ⟨hσ, hp'⟩
        · simp only [hname, ↓reduceIte, wp_block]
          subst hσ
          exact ⟨hp', fun _ hq' ↦ hq'⟩
    | call _ => intro _; trivial
  exact hmono S himpl

end BlockRulesAndExpansion

section Derivations

/-- Inductive derivation trees for Correctness-by-Construction (CbC) and CbC-Block: each
constructor corresponds to one refinement rule deriving a concrete statement `S` satisfying
`{P} S {Q}`. -/
inductive CbCDerivation {State : Type u} (env : String → MethodSpec State) :
    (State → Prop) → Stmt State → (State → Prop) → Prop where
  /-- Refinement to `skip`. -/
  | skip {P Q : State → Prop} :
      (∀ σ, P σ → Q σ) → CbCDerivation env P .skip Q
  /-- Refinement to state assignment `assign f`. -/
  | assign {P Q : State → Prop} (f : State → State) :
      (∀ σ, P σ → Q (f σ)) → CbCDerivation env P (.assign f) Q
  /-- Sequential composition refinement via intermediate condition `M`. -/
  | seq {P M Q : State → Prop} {S₁ S₂ : Stmt State} :
      CbCDerivation env P S₁ M → CbCDerivation env M S₂ Q →
      CbCDerivation env P (.seq S₁ S₂) Q
  /-- Multi-branch guarded selection refinement. -/
  | cond {P Q : State → Prop} (branches : List ((State → Prop) × Stmt State)) :
      (∀ b ∈ branches, CbCDerivation env (fun σ ↦ P σ ∧ b.1 σ) b.2 Q) →
      (∀ σ, P σ → ∃ b ∈ branches, b.1 σ) →
      CbCDerivation env P (.cond branches) Q
  /-- Guarded repetition refinement with invariant `I`, integer variant `V`, and body `body`. -/
  | loop {P Q : State → Prop} (I : State → Prop) (V : State → Int) (G : State → Prop)
      (body : Stmt State) :
      (∀ σ, P σ → I σ) →
      (∀ σ, I σ ∧ ¬ G σ → Q σ) →
      CbCDerivation env (fun σ ↦ I σ ∧ G σ) body I →
      (∀ V₀ : Int, CbCDerivation env (fun σ ↦ I σ ∧ G σ ∧ V σ = V₀) body
        (fun σ ↦ 0 ≤ V σ ∧ V σ < V₀)) →
      CbCDerivation env P (.loop I V G body) Q
  /-- Precondition weakening (`P ⟹ P'`). -/
  | weakenPre {P P' Q : State → Prop} {S : Stmt State} :
      (∀ σ, P σ → P' σ) → CbCDerivation env P' S Q → CbCDerivation env P S Q
  /-- Postcondition strengthening (`Q' ⟹ Q`). -/
  | strengthenPost {P Q' Q : State → Prop} {S : Stmt State} :
      (∀ σ, Q' σ → Q σ) → CbCDerivation env P S Q' → CbCDerivation env P S Q
  /-- Method call refinement. -/
  | call {P Q : State → Prop} (m : String) :
      (∀ σ, P σ → (env m).pre σ) →
      (∀ σ₀ σ₁, P σ₀ → (env m).post σ₀ σ₁ → Q σ₁) →
      CbCDerivation env P (.call m) Q
  /-- Block-Introduction followed by Block-Instantiation
  (`{P} S {Q} ⊑ {P'} Block B {Q'} ⊑ body`). -/
  | block {P P' Q' Q : State → Prop} (name : String) {body : Stmt State} :
      (∀ σ, P σ → P' σ) →
      (∀ σ, Q' σ → Q σ) →
      CbCDerivation env P' body Q' →
      CbCDerivation env P body Q

/-- Every statement constructed by a `CbCDerivation` is concrete (free of `hole` and `block`). -/
theorem CbCDerivation.isConcrete {State : Type u} {env : String → MethodSpec State}
    {P Q : State → Prop} {S : Stmt State} (d : CbCDerivation env P S Q) : S.IsConcrete := by
  induction d with
  | skip _ => trivial
  | assign _ _ => trivial
  | seq _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | cond _ _ _ ih => exact (Stmt.isConcrete_cond _).2 ih
  | loop _ _ _ _ _ _ _ _ ihBody _ => exact ihBody
  | weakenPre _ _ ih => exact ih
  | strengthenPost _ _ ih => exact ih
  | call _ _ _ => trivial
  | block _ _ _ _ ih => exact ih

/-- **Main Correctness-by-Construction Soundness Theorem**: every statement `S` constructed by a
`CbCDerivation env P S Q` satisfies the total-correctness Hoare triple `{P} S {Q}`. -/
theorem CbCDerivation.sound {State : Type u} {env : String → MethodSpec State}
    {P Q : State → Prop} {S : Stmt State} (d : CbCDerivation env P S Q) :
    HoareValid env P S Q := by
  induction d with
  | skip h => exact (hoareValid_skip_iff env _ _).2 h
  | assign f h => exact (hoareValid_assign_iff env _ f _).2 h
  | seq _ _ ih₁ ih₂ => exact (hoareValid_seq_iff env _ _ _ _).2 ⟨_, ih₁, ih₂⟩
  | cond branches _ hex ih => exact (hoareValid_cond_iff env _ branches _).2 ⟨hex, ih⟩
  | loop I V G body hinit hexit _ _ ihBody ihVar =>
      exact hoareValid_loop_of_invariant env _ I V G body _ hinit hexit ihBody ihVar
  | weakenPre himp _ ih => exact hoareValid_weakenPre env _ _ _ _ himp ih
  | strengthenPost himp _ ih => exact hoareValid_strengthenPost env _ _ _ _ himp ih
  | call m hpre hpost => exact (hoareValid_call_iff env _ m _).2 ⟨hpre, hpost⟩
  | block _ hpre hpost _ ih =>
      exact hoareValid_weakenPre env _ _ _ _ hpre
        (hoareValid_strengthenPost env _ _ _ _ hpost ih)

/-- Every statement `S` constructed by a `CbCDerivation env P S Q` satisfies the dynamic-logic
diamond modality `P ⟹ ⟨S⟩ Q`. -/
theorem CbCDerivation.diamond {State : Type u} {env : String → MethodSpec State}
    {P Q : State → Prop} {S : Stmt State} (d : CbCDerivation env P S Q) :
    Diamond env P S Q :=
  hoareValid_imp_diamond env d.isConcrete d.sound

end Derivations

section NonVacuityAndSharpness

/-- Trivial total method environment over integer variable states `String → Int`. -/
def trivialMethodEnv : String → MethodSpec (String → Int) :=
  fun _ ↦ MethodSpec.ofTotalFun (fun _ ↦ True) (fun _ _ ↦ True) id (fun _ _ ↦ trivial)

/-- Concrete GCL statement swapping `"x"` and `"y"` via a temporary variable `"tmp"`. -/
def intSwapStmt : Stmt (String → Int) :=
  Stmt.seq
    (Stmt.varAssign "tmp" (fun σ ↦ σ "x"))
    (Stmt.seq
      (Stmt.varAssign "x" (fun σ ↦ σ "y"))
      (Stmt.varAssign "y" (fun σ ↦ σ "tmp")))

/-- Non-vacuous intended-domain witness: a complete `CbCDerivation` over integer variable states
`String → Int` proving `intSwapStmt` swaps `"x"` and `"y"`. -/
theorem intSwapDerivation (a b : Int) :
    CbCDerivation trivialMethodEnv
      (fun σ ↦ σ "x" = a ∧ σ "y" = b)
      intSwapStmt
      (fun σ ↦ σ "x" = b ∧ σ "y" = a) := by
  rw [intSwapStmt, Stmt.varAssign_def, Stmt.varAssign_def, Stmt.varAssign_def]
  refine CbCDerivation.seq
    (M := fun σ ↦ σ "tmp" = a ∧ σ "x" = a ∧ σ "y" = b)
    (CbCDerivation.assign (fun (σ : String → Int) v ↦ if v = "tmp" then σ "x" else σ v) ?_) ?_
  · intro σ ⟨hx, hy⟩
    simp [hx, hy]
  · refine CbCDerivation.seq
      (M := fun σ ↦ σ "tmp" = a ∧ σ "x" = b ∧ σ "y" = b)
      (CbCDerivation.assign (fun (σ : String → Int) v ↦ if v = "x" then σ "y" else σ v) ?_)
      (CbCDerivation.assign (fun (σ : String → Int) v ↦ if v = "y" then σ "tmp" else σ v) ?_)
    · intro σ ⟨htmp, _, hy⟩
      simp [htmp, hy]
    · intro σ ⟨htmp, hx, _⟩
      simp [htmp, hx]

/-- The integer-swap `CbCDerivation` establishes both `HoareValid` and `Diamond` for `intSwapStmt`.
-/
theorem intSwapDerivation_sound (a b : Int) :
    HoareValid trivialMethodEnv
      (fun σ ↦ σ "x" = a ∧ σ "y" = b)
      intSwapStmt
      (fun σ ↦ σ "x" = b ∧ σ "y" = a) ∧
    Diamond trivialMethodEnv
      (fun σ ↦ σ "x" = a ∧ σ "y" = b)
      intSwapStmt
      (fun σ ↦ σ "x" = b ∧ σ "y" = a) :=
  ⟨(intSwapDerivation a b).sound, (intSwapDerivation a b).diamond⟩

/-- Sharpness counterexample: omitting the strictly decreasing non-negative variant condition in the
Repetition rule admits a non-terminating loop (`do [True, 0] True → skip od`) that satisfies the
initialization, exit, and invariant-preservation conditions while failing both `HoareValid` and
`Diamond`. -/
theorem not_loop_valid_without_variant :
    let env : String → MethodSpec Int :=
      fun _ ↦ MethodSpec.ofTotalFun (fun _ ↦ True) (fun _ _ ↦ True) id (fun _ _ ↦ trivial)
    let P : Int → Prop := fun _ ↦ True
    let I : Int → Prop := fun _ ↦ True
    let V : Int → Int := fun _ ↦ 0
    let G : Int → Prop := fun _ ↦ True
    let Q : Int → Prop := fun _ ↦ False
    (∀ σ, P σ → I σ) ∧
    (∀ σ, I σ ∧ ¬ G σ → Q σ) ∧
    HoareValid env (fun σ ↦ I σ ∧ G σ) .skip I ∧
    ¬ HoareValid env P (.loop I V G .skip) Q ∧
    ¬ Diamond env P (.loop I V G .skip) Q := by
  intro env P I V G Q
  refine ⟨fun _ h ↦ h, fun _ ⟨_, hn⟩ ↦ hn trivial, fun _ _ ↦ trivial, ?_, ?_⟩
  · intro hvalid
    have hloop : LoopWp (WpHom env .skip) G Q 0 := hvalid 0 trivial
    have hfalse : ∀ σ, LoopWp (WpHom env .skip) G Q σ → False := by
      intro σ hl
      exact LoopWp.ind (Inv := fun _ ↦ False) (fun _ hnG _ ↦ hnG trivial)
        (fun _ _ ih ↦ ih) σ hl
    exact hfalse 0 hloop
  · intro hdiam
    rcases hdiam 0 trivial with ⟨σ', _, hq⟩
    exact hq

end NonVacuityAndSharpness

end HoareRefinement
