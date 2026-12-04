module

public import PaperLib.Logic.TransitionSystem.InternalPi.SemanticInteraction
import Mathlib.Data.Finset.Insert

/-!
# Polyadic Internal π-Calculus: Up-To Context and `(contr, ≈)` with Non-Interaction

This module formalizes the repaired bisimulation up-to static context and up-to `(contr, ≈)`
technique with syntactic non-interaction (`InternalPi.IsPiBisimUpToContextExpansionWeakBisim`) for
fresh-binder weak bisimilarity (`InternalPi.PiWeakBisim`) in the polyadic internal π-calculus (πI):

- **Definition (`InternalPi.IsPiBisimUpToContextExpansionWeakBisim`)**: silent transitions are
  closed up to contraction (`PiContracts`) and visible transitions up to weak bisimilarity
  (`PiWeakBisim`), with both clauses requiring syntactic static-context non-interaction
  `CannotInteractCtx env C P' ∧ CannotInteractCtx env C Q'` on the target hole-fillers `P', Q'`.
- **Strong bisimulation inclusion**:
  `InternalPi.IsPiStrongBisimulation.isPiBisimUpToContextExpansionWeakBisim`.
- **Closure under silent reductions and visible transitions**:
  `InternalPi.IsPiBisimUpToContextExpansionWeakBisim.tauStar_closed`,
  `InternalPi.IsPiBisimUpToContextExpansionWeakBisim.tauStar_of_staticCtx`,
  `InternalPi.IsPiBisimUpToContextExpansionWeakBisim.visible_closed`, and
  `InternalPi.IsPiBisimUpToContextExpansionWeakBisim.visible_of_staticCtx`.
- **Soundness**: `InternalPi.IsPiBisimUpToContextExpansionWeakBisim.subset_piWeakBisim` and
  `InternalPi.IsPiBisimUpToContextExpansionWeakBisim.piWeakBisim`.

## Formalization Notes

None.

All results are proved under standard Lean axioms.
-/

public section

namespace InternalPi

universe u v

/-! ### Private Freshness, Context, Transfer, and Non-Interaction Helpers -/

section Helpers

variable {Name : Type u} {Const : Type v} [DecidableEq Name] {env : ConstEnv Name Const}

private theorem fn_subset_of_tauStar (henv : env.IsClosed) {P Q : Proc Name Const}
    (h : (P, Q) ∈ SetRel.tauStar (procLTS env) .tau) : Q.fn ⊆ P.fn := by
  rw [SetRel.mem_tauStar_iff] at h
  induction h with
  | refl => exact Finset.Subset.rfl
  | tail _ hs ih => exact (Step.fn_subset_of_tau henv ((mem_procLTS_iff ..).mp hs)).trans ih

private theorem tauStar_head_equivAlpha {P P₀ Q : Proc Name Const} (hα : P.EquivAlpha P₀)
    (h : (P₀, Q) ∈ SetRel.tauStar (procLTS env) .tau) :
    (P, Q) ∈ SetRel.tauStar (procLTS env) .tau ∨ P.EquivAlpha Q := by
  rw [SetRel.mem_tauStar_iff] at h
  rcases Relation.ReflTransGen.cases_head h with rfl | ⟨R, hs, hrest⟩
  · exact Or.inr hα
  · exact Or.inl (SetRel.tauStar_head ((mem_procLTS_iff ..).mpr
      (Step.alpha hα ((mem_procLTS_iff ..).mp hs))) (SetRel.mem_tauStar_iff.mpr hrest))

private theorem strictWeakStep_of_equivAlpha {μ : Action Name} {P P₀ Q : Proc Name Const}
    (hα : P.EquivAlpha P₀) (h : (P₀, Q) ∈ SetRel.strictWeakStep (procLTS env) .tau μ) :
    (P, Q) ∈ SetRel.strictWeakStep (procLTS env) .tau μ := by
  rcases SetRel.mem_strictWeakStep_iff.mp h with ⟨P₁, P₂, h1, h2, h3⟩
  rcases tauStar_head_equivAlpha hα h1 with h1' | hα'
  · exact SetRel.mem_strictWeakStep_iff.mpr ⟨P₁, P₂, h1', h2, h3⟩
  · exact SetRel.mem_strictWeakStep_iff.mpr
      ⟨P, P₂, SetRel.tauStar_refl _ _ P, (mem_procLTS_iff ..).mpr
        (Step.alpha hα' ((mem_procLTS_iff ..).mp h2)), h3⟩

private theorem weakStep_of_equivAlpha_of_ne {μ : Action Name} (hμ : μ ≠ .tau)
    {P P₀ Q : Proc Name Const} (hα : P.EquivAlpha P₀)
    (h : (P₀, Q) ∈ SetRel.weakStep (procLTS env) .tau μ) :
    (P, Q) ∈ SetRel.weakStep (procLTS env) .tau μ := by
  rw [← SetRel.strictWeakStep_eq_weakStep_of_ne (procLTS env) hμ] at h ⊢
  exact strictWeakStep_of_equivAlpha hα h

omit [DecidableEq Name] in
private theorem perm_ne_tau {μ : Action Name} (hμ : μ ≠ .tau) (π : Equiv.Perm Name) :
    μ.perm π ≠ .tau :=
  fun h => hμ (by simpa using congrArg (Action.perm π⁻¹) h)

omit [DecidableEq Name] in
private theorem eqOn_inv {F : Finset Name} {σ : Equiv.Perm Name} (h : ∀ x ∈ F, σ x = x) :
    ∀ x ∈ F, σ⁻¹ x = x :=
  fun x hx => Equiv.Perm.inv_eq_iff_eq.mpr (h x hx).symm

private theorem tauStar_resList {cs : List Name} {P Q : Proc Name Const}
    (h : (P, Q) ∈ SetRel.tauStar (procLTS env) .tau) :
    (Proc.resList cs P, Proc.resList cs Q) ∈ SetRel.tauStar (procLTS env) .tau := by
  rw [SetRel.mem_tauStar_iff] at h ⊢
  induction h with
  | refl => exact .refl
  | tail _ hs ih =>
    exact ih.tail ((mem_procLTS_iff ..).mpr (Step.resList ((mem_procLTS_iff ..).mp hs) (by simp)))

private theorem tauStar_parR {P Q Q' : Proc Name Const}
    (h : (Q, Q') ∈ SetRel.tauStar (procLTS env) .tau) :
    (Proc.par P Q, Proc.par P Q') ∈ SetRel.tauStar (procLTS env) .tau := by
  rw [SetRel.mem_tauStar_iff] at h ⊢
  induction h with
  | refl => exact .refl
  | tail _ hs ih =>
    exact ih.tail ((mem_procLTS_iff ..).mpr (Step.parR ((mem_procLTS_iff ..).mp hs) (by simp)))

private theorem tauStar_nestedStaticCtx (C : NestedStaticCtx Name Const) {P Q : Proc Name Const}
    (h : (P, Q) ∈ SetRel.tauStar (procLTS env) .tau) :
    (C.plug P, C.plug Q) ∈ SetRel.tauStar (procLTS env) .tau := by
  induction C with
  | hole => rw [NestedStaticCtx.plug_hole, NestedStaticCtx.plug_hole]; exact h
  | parL R C ih => rw [NestedStaticCtx.plug_parL, NestedStaticCtx.plug_parL]; exact tauStar_parR ih
  | res a C ih =>
    rw [NestedStaticCtx.plug_res, NestedStaticCtx.plug_res]
    simpa [Proc.resList_cons, Proc.resList_nil] using tauStar_resList (cs := [a]) ih

private theorem step_nestedStaticCtx {μ : Action Name} (C : NestedStaticCtx Name Const)
    {P Q : Proc Name Const} (h : Step env μ P Q)
    (hres : ∀ c ∈ C.resNames, c ∉ μ.names) (hfn : ∀ b ∈ μ.bn, b ∉ C.fn) :
    Step env μ (C.plug P) (C.plug Q) := by
  induction C with
  | hole => rw [NestedStaticCtx.plug_hole, NestedStaticCtx.plug_hole]; exact h
  | parL R C ih =>
    rw [NestedStaticCtx.plug_parL, NestedStaticCtx.plug_parL]
    exact Step.parR
      (ih (fun c hc => hres c (NestedStaticCtx.resNames_parL R C ▸ hc))
        (fun b hb hm => hfn b hb (NestedStaticCtx.fn_parL R C ▸ Finset.mem_union_right _ hm)))
      (fun b hb hm => hfn b hb (NestedStaticCtx.fn_parL R C ▸ Finset.mem_union_left _ hm))
  | res a C ih =>
    rw [NestedStaticCtx.plug_res, NestedStaticCtx.plug_res]
    have ha : a ∉ μ.names := hres a (NestedStaticCtx.resNames_res a C ▸ List.mem_cons_self ..)
    have hfn' : ∀ b ∈ μ.bn, b ∉ C.fn := by
      intro b hb hm
      by_cases hba : b = a
      · exact ha (hba ▸ Action.names_def μ ▸ Finset.mem_union_right _ (List.mem_toFinset.mpr hb))
      · exact hfn b hb (NestedStaticCtx.fn_res a C ▸ Finset.mem_erase.mpr ⟨hba, hm⟩)
    exact Step.res (ih (fun c hc => hres c (NestedStaticCtx.resNames_res a C ▸
      List.mem_cons_of_mem a hc)) hfn') ha

private theorem strictWeakStep_nestedStaticCtx {μ : Action Name} (C : NestedStaticCtx Name Const)
    {P Q : Proc Name Const} (h : (P, Q) ∈ SetRel.strictWeakStep (procLTS env) .tau μ)
    (hres : ∀ c ∈ C.resNames, c ∉ μ.names) (hfn : ∀ b ∈ μ.bn, b ∉ C.fn) :
    (C.plug P, C.plug Q) ∈ SetRel.strictWeakStep (procLTS env) .tau μ := by
  rcases SetRel.mem_strictWeakStep_iff.mp h with ⟨P₁, P₂, h1, h2, h3⟩
  exact SetRel.mem_strictWeakStep_iff.mpr
    ⟨C.plug P₁, C.plug P₂, tauStar_nestedStaticCtx C h1,
      (mem_procLTS_iff ..).mpr (step_nestedStaticCtx C ((mem_procLTS_iff ..).mp h2) hres hfn),
      tauStar_nestedStaticCtx C h3⟩

private theorem weakStep_nestedStaticCtx {μ : Action Name} (C : NestedStaticCtx Name Const)
    {P Q : Proc Name Const} (h : (P, Q) ∈ SetRel.weakStep (procLTS env) .tau μ)
    (hres : ∀ c ∈ C.resNames, c ∉ μ.names) (hfn : ∀ b ∈ μ.bn, b ∉ C.fn) :
    (C.plug P, C.plug Q) ∈ SetRel.weakStep (procLTS env) .tau μ := by
  rcases SetRel.mem_weakStep_iff_strictWeakStep_or_eq_tau.mp h with hstr | ⟨rfl, rfl⟩
  · exact SetRel.strictWeakStep_subset_weakStep _ _ _
      (strictWeakStep_nestedStaticCtx C hstr hres hfn)
  · exact SetRel.mem_weakStep_tau_iff.mpr (SetRel.tauStar_refl _ _ _)

omit [DecidableEq Name] in
private theorem nestedPerm_one (C : NestedStaticCtx Name Const) : C.perm 1 = C := by
  induction C with
  | hole => exact NestedStaticCtx.perm_hole 1
  | parL R C ih => simp [ih]
  | res a C ih => simp [ih]

omit [DecidableEq Name] in
private theorem nestedPerm_mul (π₁ π₂ : Equiv.Perm Name) (C : NestedStaticCtx Name Const) :
    (C.perm π₂).perm π₁ = C.perm (π₁ * π₂) := by
  induction C with
  | hole => simp
  | parL R C ih => simp [Proc.perm_mul, ih]
  | res a C ih => simp [ih]

omit [DecidableEq Name] in
private theorem nestedPerm_perm_inv (π : Equiv.Perm Name) (C : NestedStaticCtx Name Const) :
    (C.perm π⁻¹).perm π = C := by
  rw [nestedPerm_mul, mul_inv_cancel, nestedPerm_one]

omit [DecidableEq Name] in
private theorem plug_perm_inv (π : Equiv.Perm Name) (C : NestedStaticCtx Name Const)
    (P : Proc Name Const) : (C.plug (P.perm π)).perm π⁻¹ = (C.perm π⁻¹).plug P := by
  rw [← NestedStaticCtx.plug_perm, Proc.perm_inv_perm]

omit [DecidableEq Name] in
private theorem plug_perm_inv_right (π : Equiv.Perm Name) (C : NestedStaticCtx Name Const)
    (P : Proc Name Const) : ((C.perm π⁻¹).plug P).perm π = C.plug (P.perm π) := by
  rw [← NestedStaticCtx.plug_perm, nestedPerm_perm_inv]

private theorem piContracts_step_left {P Q P' : Proc Name Const} {μ : Action Name}
    (h : PiContracts env P Q) (hs : Step env μ P P') (hfr : ∀ b ∈ μ.bn, b ∉ Q.fn) :
    ∃ Q', (Q, Q') ∈ SetRel.optStep (procLTS env) .tau μ ∧ PiContracts env P' Q' := by
  rcases (piExpands_iff ..).mp ((piContracts_iff ..).mp h) with ⟨E, hE, h1⟩
  obtain ⟨Q', hQ', h2⟩ := hE.step_right h1 hs hfr
  exact ⟨Q', hQ', (piContracts_iff ..).mpr ((piExpands_iff ..).mpr ⟨E, hE, h2⟩)⟩

private theorem piContracts_step_right {P Q Q' : Proc Name Const} {μ : Action Name}
    (h : PiContracts env P Q) (hs : Step env μ Q Q') (hfr : ∀ b ∈ μ.bn, b ∉ P.fn) :
    ∃ P', (P, P') ∈ SetRel.strictWeakStep (procLTS env) .tau μ ∧ PiContracts env P' Q' := by
  rcases (piExpands_iff ..).mp ((piContracts_iff ..).mp h) with ⟨E, hE, h1⟩
  obtain ⟨P', hP', h2⟩ := hE.step_left h1 hs hfr
  exact ⟨P', hP', (piContracts_iff ..).mpr ((piExpands_iff ..).mpr ⟨E, hE, h2⟩)⟩

private theorem piContracts_tauStar_right {P Q Q' : Proc Name Const}
    (h : PiContracts env P Q) (hτ : (Q, Q') ∈ SetRel.tauStar (procLTS env) .tau) :
    ∃ P', (P, P') ∈ SetRel.tauStar (procLTS env) .tau ∧ PiContracts env P' Q' := by
  rcases (piExpands_iff ..).mp ((piContracts_iff ..).mp h) with ⟨E, hE, h1⟩
  obtain ⟨P', hP', h2⟩ := hE.tauStar_left h1 hτ
  exact ⟨P', hP', (piContracts_iff ..).mpr ((piExpands_iff ..).mpr ⟨E, hE, h2⟩)⟩

private theorem piContracts_strictWeakStep_right (henv : env.IsClosed) {P Q Q' : Proc Name Const}
    {μ : Action Name} (h : PiContracts env P Q)
    (hstr : (Q, Q') ∈ SetRel.strictWeakStep (procLTS env) .tau μ) (hfr : ∀ b ∈ μ.bn, b ∉ P.fn) :
    ∃ P', (P, P') ∈ SetRel.strictWeakStep (procLTS env) .tau μ ∧ PiContracts env P' Q' := by
  rcases (piExpands_iff ..).mp ((piContracts_iff ..).mp h) with ⟨E, hE, h1⟩
  obtain ⟨P', hP', h2⟩ := hE.strictWeakStep_left henv h1 hstr hfr
  exact ⟨P', hP', (piContracts_iff ..).mpr ((piExpands_iff ..).mpr ⟨E, hE, h2⟩)⟩

private theorem piWeakBisim_step {P Q P' : Proc Name Const} {μ : Action Name}
    (h : PiWeakBisim env P Q) (hs : Step env μ P P') (hfr : ∀ b ∈ μ.bn, b ∉ Q.fn) :
    ∃ Q', (Q, Q') ∈ SetRel.weakStep (procLTS env) .tau μ ∧ PiWeakBisim env P' Q' := by
  rcases (piWeakBisim_iff ..).mp h with ⟨B, hB, h1⟩
  obtain ⟨Q', hQ', h2⟩ := hB.step h1 hs hfr
  exact ⟨Q', hQ', (piWeakBisim_iff ..).mpr ⟨B, hB, h2⟩⟩

private theorem piWeakBisim_tauStar {P Q P' : Proc Name Const}
    (h : PiWeakBisim env P Q) (hτ : (P, P') ∈ SetRel.tauStar (procLTS env) .tau) :
    ∃ Q', (Q, Q') ∈ SetRel.tauStar (procLTS env) .tau ∧ PiWeakBisim env P' Q' := by
  rcases (piWeakBisim_iff ..).mp h with ⟨B, hB, h1⟩
  obtain ⟨Q', hQ', h2⟩ := hB.tauStar h1 hτ
  exact ⟨Q', hQ', (piWeakBisim_iff ..).mpr ⟨B, hB, h2⟩⟩

private theorem piWeakBisim_weakStep (henv : env.IsClosed) {P Q P' : Proc Name Const}
    {μ : Action Name} (h : PiWeakBisim env P Q)
    (hw : (P, P') ∈ SetRel.weakStep (procLTS env) .tau μ) (hfr : ∀ b ∈ μ.bn, b ∉ Q.fn) :
    ∃ Q', (Q, Q') ∈ SetRel.weakStep (procLTS env) .tau μ ∧ PiWeakBisim env P' Q' := by
  rcases (piWeakBisim_iff ..).mp h with ⟨B, hB, h1⟩
  obtain ⟨Q', hQ', h2⟩ := hB.weakStep henv h1 hw hfr
  exact ⟨Q', hQ', (piWeakBisim_iff ..).mpr ⟨B, hB, h2⟩⟩

private theorem step_fresh_bn_avoid [Infinite Name] (henv : env.IsClosed)
    {μ : Action Name} {P P' : Proc Name Const} (h : Step env μ P P')
    (F T : Finset Name) (hF : ∀ b ∈ μ.bn, b ∉ F) :
    ∃ π : Equiv.Perm Name,
      (∀ x ∈ P.fn, π x = x) ∧ (∀ x ∈ F, π x = x) ∧ (∀ x ∈ μ.fn, π x = x) ∧
      Step env (μ.perm π) P (P'.perm π) ∧ ∀ b ∈ (μ.perm π).bn, b ∉ T := by
  have hwf := h.isWellFormed
  have hdisj : ∀ b ∈ μ.bn, b ∉ P.fn ∪ F ∪ μ.fn := by
    intro b hb hmem
    have h' := ((Action.isWellFormed_iff μ P.fn).mp hwf).2 b hb
    simp only [Finset.mem_union] at hmem
    rcases hmem with (h1 | h2) | h3
    · exact h'.2 h1
    · exact hF b hb h2
    · exact h'.1 h3
  obtain ⟨π, hfix, hfresh⟩ :=
    exists_perm_fix_finset_disjoint (P.fn ∪ F ∪ μ.fn) T hwf.nodup hdisj
  have hfixP : ∀ x ∈ P.fn, π x = x := fun x hx => hfix x (by simp [hx])
  refine ⟨π, hfixP, fun x hx => hfix x (by simp [hx]), fun x hx => hfix x (by simp [hx]),
    Step.alpha (Proc.EquivAlpha.perm_of_eqOn_fn hfixP).symm (h.perm henv π), fun y hy => ?_⟩
  rw [Action.perm_bn, List.mem_map] at hy; rcases hy with ⟨b, hb, rfl⟩; exact hfresh b hb

private theorem piContracts_staticCtx_id (env : ConstEnv Name Const) (P : Proc Name Const) :
    PiContracts env P (StaticCtx.id.plug P) := by
  let B : SetRel (Proc Name Const) (Proc Name Const) := {p | p.1.EquivAlpha (.par .nil p.2)}
  rw [piContracts_iff, piExpands_iff]
  refine ⟨B, ?_, by simp [B, Proc.EquivAlpha.refl]⟩
  rw [isPiExpansion_iff]
  rintro W X (hWα : W.EquivAlpha (.par .nil X))
  refine ⟨fun μ W' hs _ => ?_, fun μ X' hs _ => ?_⟩
  · rcases Step.par_inv (Step.alpha hWα.symm hs) with
      ⟨_, hnil, _, _⟩ | ⟨X', hX', _, hW'α⟩ | ⟨_, _, _, _, _, hnil, _, _⟩
    · exact (Step.not_nil hnil).elim
    · exact ⟨X', SetRel.mem_strictWeakStep_of_step Action.tau ((mem_procLTS_iff ..).mpr hX'), hW'α⟩
    · exact (Step.not_nil hnil).elim
  · exact ⟨.par .nil X', SetRel.mem_optStep_of_step Action.tau
      ((mem_procLTS_iff ..).mpr (Step.alpha hWα (Step.parR hs (by simp)))), .refl _⟩

omit [DecidableEq Name] in
private theorem cannotInteractCtx_id (env : ConstEnv Name Const) (P : Proc Name Const) :
    CannotInteractCtx env StaticCtx.id P := by
  rw [cannotInteractCtx_iff, cannotInteractProc_iff]; simp

private theorem semCannotInteractNestedCtx_of_tauStar
    {C : NestedStaticCtx Name Const} {P P' : Proc Name Const}
    (hci : SemCannotInteractNestedCtx env C P)
    (hτ : (P, P') ∈ SetRel.tauStar (procLTS env) .tau) :
    SemCannotInteractNestedCtx env C P' := by
  induction C with
  | hole => exact (semCannotInteractNestedCtx_hole env P').mpr trivial
  | parL R C ih =>
    rcases (semCannotInteractNestedCtx_parL env R C P).mp hci with ⟨hR, hC⟩
    exact (semCannotInteractNestedCtx_parL env R C P').mpr
      ⟨(hR.symm.of_tauStar_left (tauStar_nestedStaticCtx C hτ)).symm, ih hC⟩
  | res a C ih =>
    exact (semCannotInteractNestedCtx_res env a C P').mpr
      (ih ((semCannotInteractNestedCtx_res env a C P).mp hci))

private theorem semCannotInteractNestedCtx_of_weakStep (henv : env.IsClosed)
    {μ : Action Name} {C : NestedStaticCtx Name Const} {P P' : Proc Name Const}
    (hci : SemCannotInteractNestedCtx env C P)
    (hw : (P, P') ∈ SetRel.weakStep (procLTS env) .tau μ)
    (hres : ∀ c ∈ C.resNames, c ∉ μ.names) (hfn : ∀ b ∈ μ.bn, b ∉ C.fn) :
    SemCannotInteractNestedCtx env C P' := by
  induction C with
  | hole => exact (semCannotInteractNestedCtx_hole env P').mpr trivial
  | parL R C ih =>
    rcases (semCannotInteractNestedCtx_parL env R C P).mp hci with ⟨hR, hC⟩
    have hfrR : ∀ b ∈ μ.bn, b ∉ R.fn :=
      fun b hb hm => hfn b hb (NestedStaticCtx.fn_parL R C ▸ Finset.mem_union_left _ hm)
    have hfrC : ∀ b ∈ μ.bn, b ∉ C.fn :=
      fun b hb hm => hfn b hb (NestedStaticCtx.fn_parL R C ▸ Finset.mem_union_right _ hm)
    have hres' : ∀ c ∈ C.resNames, c ∉ μ.names :=
      fun c hc => hres c (NestedStaticCtx.resNames_parL R C ▸ hc)
    rcases SetRel.mem_weakStep_iff.mp (weakStep_nestedStaticCtx C hw hres' hfrC) with
      ⟨A, B, h1, h2, h3⟩
    have hRA : SemCannotInteractProc env R A := (hR.symm.of_tauStar_left h1).symm
    have hRB : SemCannotInteractProc env R B := by
      rcases SetRel.mem_optStep_iff.mp h2 with hs | ⟨_, rfl⟩
      · exact (hRA.symm.of_step_left ((mem_procLTS_iff ..).mp hs) hfrR henv).symm
      · exact hRA
    exact (semCannotInteractNestedCtx_parL env R C P').mpr
      ⟨(hRB.symm.of_tauStar_left h3).symm, ih hC hres' hfrC⟩
  | res a C ih =>
    have ha : a ∉ μ.names := hres a (NestedStaticCtx.resNames_res a C ▸ List.mem_cons_self ..)
    have hfn' : ∀ b ∈ μ.bn, b ∉ C.fn := by
      intro b hb hm
      by_cases hba : b = a
      · exact ha (hba ▸ Action.names_def μ ▸ Finset.mem_union_right _ (List.mem_toFinset.mpr hb))
      · exact hfn b hb (NestedStaticCtx.fn_res a C ▸ Finset.mem_erase.mpr ⟨hba, hm⟩)
    exact (semCannotInteractNestedCtx_res env a C P').mpr
      (ih ((semCannotInteractNestedCtx_res env a C P).mp hci)
        (fun c hc => hres c (NestedStaticCtx.resNames_res a C ▸ List.mem_cons_of_mem a hc)) hfn')

private theorem nestedCtx_tau_step_pair (henv : env.IsClosed)
    {C : NestedStaticCtx Name Const} {P Q W : Proc Name Const}
    (hciP : SemCannotInteractNestedCtx env C P) (hciQ : SemCannotInteractNestedCtx env C Q)
    (h : Step env .tau (C.plug P) W) :
    (∃ C' : NestedStaticCtx Name Const,
      W.EquivAlpha (C'.plug P) ∧
      SemCannotInteractNestedCtx env C' P ∧ SemCannotInteractNestedCtx env C' Q ∧
      ∃ W', Step env .tau (C.plug Q) W' ∧ W'.EquivAlpha (C'.plug Q)) ∨
    (∃ P' : Proc Name Const,
      Step env .tau P P' ∧ W.EquivAlpha (C.plug P') ∧ SemCannotInteractNestedCtx env C P') := by
  induction C generalizing W with
  | hole =>
    rw [NestedStaticCtx.plug_hole] at h
    exact Or.inr ⟨W, h, by simpa using Proc.EquivAlpha.refl W,
      (semCannotInteractNestedCtx_hole env W).mpr trivial⟩
  | parL R C ih =>
    rw [NestedStaticCtx.plug_parL] at h
    rcases (semCannotInteractNestedCtx_parL env R C P).mp hciP with ⟨hRP, hCP⟩
    rcases (semCannotInteractNestedCtx_parL env R C Q).mp hciQ with ⟨hRQ, hCQ⟩
    rcases Step.par_inv h with ⟨R', hR', _, hWα⟩ | ⟨M, hM, _, hWα⟩ | ⟨_, ν, R', M, hio, hR', hM, _⟩
    · refine Or.inl ⟨.parL R' C, by simpa using hWα,
        (semCannotInteractNestedCtx_parL env R' C P).mpr ⟨hRP.of_tau_left hR', hCP⟩,
        (semCannotInteractNestedCtx_parL env R' C Q).mpr ⟨hRQ.of_tau_left hR', hCQ⟩,
        .par R' (C.plug Q), by rw [NestedStaticCtx.plug_parL]; exact Step.parL hR' (by simp),
        by simp [Proc.EquivAlpha.refl]⟩
    · rcases ih hCP hCQ hM with ⟨C', hMα, hC'P, hC'Q, M', hM', hM'α⟩ | ⟨P', hP', hMα, hC'P⟩
      · refine Or.inl ⟨.parL R C', by simpa using hWα.trans (.par (.refl R) hMα),
          (semCannotInteractNestedCtx_parL env R C' P).mpr
            ⟨(hRP.symm.of_tau_left hM).symm.equivAlpha_right hMα, hC'P⟩,
          (semCannotInteractNestedCtx_parL env R C' Q).mpr
            ⟨(hRQ.symm.of_tau_left hM').symm.equivAlpha_right hM'α, hC'Q⟩,
          .par R M', by rw [NestedStaticCtx.plug_parL]; exact Step.parR hM' (by simp),
          by simpa using Proc.EquivAlpha.par (.refl R) hM'α⟩
      · exact Or.inr ⟨P', hP', by simpa using hWα.trans (.par (.refl R) hMα),
          (semCannotInteractNestedCtx_parL env R C P').mpr
            ⟨(hRP.symm.of_tau_left hM).symm.equivAlpha_right hMα, hC'P⟩⟩
    · rcases (Action.isIO_iff ν).mp hio with hin | hout
      · rcases (Action.isInput_iff ν).mp hin with ⟨a, bs, rfl⟩
        rw [Action.comp_inp] at hM
        exact (((semCannotInteractProc_iff env R (C.plug P)).mp hRP).1 a
          ((canReachIn_iff env R a).mpr ⟨[], R, bs, R', by simp, .nil _, hR'⟩)
          ((canReachOut_iff env (C.plug P) a).mpr ⟨[], C.plug P, bs, M, by simp, .nil _, hM⟩)).elim
      · rcases (Action.isOutput_iff ν).mp hout with ⟨a, bs, rfl⟩
        rw [Action.comp_bout] at hM
        exact (((semCannotInteractProc_iff env R (C.plug P)).mp hRP).2 a
          ((canReachOut_iff env R a).mpr ⟨[], R, bs, R', by simp, .nil _, hR'⟩)
          ((canReachIn_iff env (C.plug P) a).mpr ⟨[], C.plug P, bs, M, by simp, .nil _, hM⟩)).elim
  | res a C ih =>
    rw [NestedStaticCtx.plug_res] at h
    obtain ⟨M, hM, hWα⟩ := Step.res_inv_of_notMem henv h (by simp)
    rcases ih ((semCannotInteractNestedCtx_res env a C P).mp hciP)
        ((semCannotInteractNestedCtx_res env a C Q).mp hciQ) hM with
      ⟨C', hMα, hC'P, hC'Q, M', hM', hM'α⟩ | ⟨P', hP', hMα, hC'P⟩
    · refine Or.inl ⟨.res a C',
        by simpa using hWα.trans (.res 1 rfl (fun _ _ => rfl) (by simpa using hMα)),
        (semCannotInteractNestedCtx_res env a C' P).mpr hC'P,
        (semCannotInteractNestedCtx_res env a C' Q).mpr hC'Q,
        .res a M', by rw [NestedStaticCtx.plug_res]; exact Step.res hM' (by simp),
        by simpa using Proc.EquivAlpha.res 1 rfl (fun _ _ => rfl) (by simpa using hM'α)⟩
    · exact Or.inr ⟨P', hP',
        by simpa using hWα.trans (.res 1 rfl (fun _ _ => rfl) (by simpa using hMα)),
        (semCannotInteractNestedCtx_res env a C P').mpr hC'P⟩

private theorem nestedCtx_visible_step_pair (henv : env.IsClosed)
    {ℓ : Action Name} (hℓ : ℓ ≠ .tau) {C : NestedStaticCtx Name Const} {P Q W : Proc Name Const}
    (hciP : SemCannotInteractNestedCtx env C P) (hciQ : SemCannotInteractNestedCtx env C Q)
    (h : Step env ℓ (C.plug P) W) (hfrC : ∀ b ∈ ℓ.bn, b ∉ C.fn)
    (hfrB : ∀ b ∈ ℓ.bn, b ∉ C.boundNames) (hfrP : ∀ b ∈ ℓ.bn, b ∉ P.fn)
    (hfrQ : ∀ b ∈ ℓ.bn, b ∉ Q.fn) :
    (∃ C' : NestedStaticCtx Name Const,
      W.EquivAlpha (C'.plug P) ∧
      SemCannotInteractNestedCtx env C' P ∧ SemCannotInteractNestedCtx env C' Q ∧
      ∃ W', Step env ℓ (C.plug Q) W' ∧ W'.EquivAlpha (C'.plug Q)) ∨
    (∃ P' : Proc Name Const,
      (∀ c ∈ C.resNames, c ∉ ℓ.names) ∧
      Step env ℓ P P' ∧ W.EquivAlpha (C.plug P') ∧ SemCannotInteractNestedCtx env C P') := by
  induction C generalizing W with
  | hole =>
    rw [NestedStaticCtx.plug_hole] at h
    exact Or.inr ⟨W, by simp, h, by simpa using Proc.EquivAlpha.refl W,
      (semCannotInteractNestedCtx_hole env W).mpr trivial⟩
  | parL R C ih =>
    rw [NestedStaticCtx.plug_parL] at h
    rcases (semCannotInteractNestedCtx_parL env R C P).mp hciP with ⟨hRP, hCP⟩
    rcases (semCannotInteractNestedCtx_parL env R C Q).mp hciQ with ⟨hRQ, hCQ⟩
    have hfrR : ∀ b ∈ ℓ.bn, b ∉ R.fn :=
      fun b hb hm => hfrC b hb (NestedStaticCtx.fn_parL R C ▸ Finset.mem_union_left _ hm)
    have hfrC' : ∀ b ∈ ℓ.bn, b ∉ C.fn :=
      fun b hb hm => hfrC b hb (NestedStaticCtx.fn_parL R C ▸ Finset.mem_union_right _ hm)
    have hfrB' : ∀ b ∈ ℓ.bn, b ∉ C.boundNames :=
      fun b hb hm => hfrB b hb (NestedStaticCtx.boundNames_parL R C ▸ hm)
    rcases Step.par_inv h with ⟨R', hR', _, hWα⟩ | ⟨M, hM, _, hWα⟩ | ⟨hcontra, _, _, _, _, _, _, _⟩
    · have hfrCP : ∀ b ∈ ℓ.bn, b ∉ (C.plug P).fn := fun b hb hm => by
        rw [NestedStaticCtx.fn_plug, Finset.mem_union, Finset.mem_sdiff] at hm
        exact hm.elim (hfrC' b hb) (fun h2 => hfrP b hb h2.1)
      have hfrCQ : ∀ b ∈ ℓ.bn, b ∉ (C.plug Q).fn := fun b hb hm => by
        rw [NestedStaticCtx.fn_plug, Finset.mem_union, Finset.mem_sdiff] at hm
        exact hm.elim (hfrC' b hb) (fun h2 => hfrQ b hb h2.1)
      refine Or.inl ⟨.parL R' C, by simpa using hWα,
        (semCannotInteractNestedCtx_parL env R' C P).mpr ⟨hRP.of_step_left hR' hfrCP henv, hCP⟩,
        (semCannotInteractNestedCtx_parL env R' C Q).mpr ⟨hRQ.of_step_left hR' hfrCQ henv, hCQ⟩,
        .par R' (C.plug Q), by rw [NestedStaticCtx.plug_parL]; exact Step.parL hR' hfrCQ,
        by simp [Proc.EquivAlpha.refl]⟩
    · rcases ih hCP hCQ hM hfrC' hfrB' with
        ⟨C', hMα, hC'P, hC'Q, M', hM', hM'α⟩ | ⟨P', hres, hP', hMα, hC'P⟩
      · refine Or.inl ⟨.parL R C', by simpa using hWα.trans (.par (.refl R) hMα),
          (semCannotInteractNestedCtx_parL env R C' P).mpr
            ⟨(hRP.symm.of_step_left hM hfrR henv).symm.equivAlpha_right hMα, hC'P⟩,
          (semCannotInteractNestedCtx_parL env R C' Q).mpr
            ⟨(hRQ.symm.of_step_left hM' hfrR henv).symm.equivAlpha_right hM'α, hC'Q⟩,
          .par R M', by rw [NestedStaticCtx.plug_parL]; exact Step.parR hM' hfrR,
          by simpa using Proc.EquivAlpha.par (.refl R) hM'α⟩
      · exact Or.inr ⟨P', by simpa using hres, hP',
          by simpa using hWα.trans (.par (.refl R) hMα),
          (semCannotInteractNestedCtx_parL env R C P').mpr
            ⟨(hRP.symm.of_step_left hM hfrR henv).symm.equivAlpha_right hMα, hC'P⟩⟩
    · exact (hℓ hcontra).elim
  | res a C ih =>
    rw [NestedStaticCtx.plug_res] at h
    have haℓ : a ∉ ℓ.names := by
      intro ha
      rcases Finset.mem_union.mp (Action.names_def ℓ ▸ ha) with hfn | hbn
      · have haCP := Step.fn_action_subset henv h hfn
        rw [Proc.fn_res] at haCP; exact (Finset.mem_erase.mp haCP).1 rfl
      · exact hfrB a (List.mem_toFinset.mp hbn)
          (NestedStaticCtx.boundNames_res a C ▸ List.mem_cons_self ..)
    obtain ⟨M, hM, hWα⟩ := Step.res_inv_of_notMem henv h haℓ
    have hfrC' : ∀ b ∈ ℓ.bn, b ∉ C.fn := by
      intro b hb hm
      by_cases hba : b = a
      · exact haℓ (hba ▸ Action.names_def ℓ ▸ Finset.mem_union_right _ (List.mem_toFinset.mpr hb))
      · exact hfrC b hb (NestedStaticCtx.fn_res a C ▸ Finset.mem_erase.mpr ⟨hba, hm⟩)
    rcases ih ((semCannotInteractNestedCtx_res env a C P).mp hciP)
        ((semCannotInteractNestedCtx_res env a C Q).mp hciQ) hM hfrC'
        (fun b hb hm => hfrB b hb (NestedStaticCtx.boundNames_res a C ▸ List.mem_cons_of_mem a hm))
      with ⟨C', hMα, hC'P, hC'Q, M', hM', hM'α⟩ | ⟨P', hres, hP', hMα, hC'P⟩
    · refine Or.inl ⟨.res a C',
        by simpa using hWα.trans (.res 1 rfl (fun _ _ => rfl) (by simpa using hMα)),
        (semCannotInteractNestedCtx_res env a C' P).mpr hC'P,
        (semCannotInteractNestedCtx_res env a C' Q).mpr hC'Q,
        .res a M', by rw [NestedStaticCtx.plug_res]; exact Step.res hM' haℓ,
        by simpa using Proc.EquivAlpha.res 1 rfl (fun _ _ => rfl) (by simpa using hM'α)⟩
    · refine Or.inr ⟨P', fun c hc => ?_, hP',
        by simpa using hWα.trans (.res 1 rfl (fun _ _ => rfl) (by simpa using hMα)),
        (semCannotInteractNestedCtx_res env a C P').mpr hC'P⟩
      rcases List.mem_cons.mp (NestedStaticCtx.resNames_res a C ▸ hc) with rfl | hc'
      · exact haℓ
      · exact hres c hc'

end Helpers

/-! ### Repaired Bisimulation Up-To Static Context and `(contr, ≈)` with Non-Interaction -/

section UpToContextExpansionWeakBisim

variable {Name : Type u} {Const : Type v} [DecidableEq Name] {env : ConstEnv Name Const}

/-- Repaired bisimulation up-to static context and up-to `(contr, ≈)` with syntactic static-context
non-interaction: silent transitions are closed up to `PiContracts` and visible transitions up to
`PiWeakBisim`, with both clauses requiring `CannotInteractCtx env C P' ∧ CannotInteractCtx env C Q'`
on the resulting context and target processes. -/
def IsPiBisimUpToContextExpansionWeakBisim (env : ConstEnv Name Const)
    (R : SetRel (Proc Name Const) (Proc Name Const)) : Prop :=
  R.IsSymm ∧
    ∀ P Q, (P, Q) ∈ R →
      (∀ P'', Step env .tau P P'' →
        ∃ (P' Q' : Proc Name Const) (C : StaticCtx Name Const),
          CannotInteractCtx env C P' ∧ CannotInteractCtx env C Q' ∧
          PiContracts env P'' (C.plug P') ∧
          (∃ Q₁, (Q, Q₁) ∈ SetRel.tauStar (procLTS env) .tau ∧
            PiContracts env Q₁ (C.plug Q')) ∧
          (P', Q') ∈ R) ∧
      (∀ ℓ P'', ℓ ≠ .tau → Step env ℓ P P'' → (∀ b ∈ ℓ.bn, b ∉ P.fn ∪ Q.fn) →
        ∃ (P' Q' : Proc Name Const) (C : StaticCtx Name Const),
          CannotInteractCtx env C P' ∧ CannotInteractCtx env C Q' ∧
          PiWeakBisim env P'' (C.plug P') ∧
          (∃ Q₁, (Q, Q₁) ∈ SetRel.weakStep (procLTS env) .tau ℓ ∧
            PiWeakBisim env Q₁ (C.plug Q')) ∧
          (P', Q') ∈ R)

/-- Definitional expansion of `IsPiBisimUpToContextExpansionWeakBisim`. -/
lemma isPiBisimUpToContextExpansionWeakBisim_def (env : ConstEnv Name Const)
    (R : SetRel (Proc Name Const) (Proc Name Const)) :
    IsPiBisimUpToContextExpansionWeakBisim env R =
      (R.IsSymm ∧
        ∀ P Q, (P, Q) ∈ R →
          (∀ P'', Step env .tau P P'' →
            ∃ (P' Q' : Proc Name Const) (C : StaticCtx Name Const),
              CannotInteractCtx env C P' ∧ CannotInteractCtx env C Q' ∧
              PiContracts env P'' (C.plug P') ∧
              (∃ Q₁, (Q, Q₁) ∈ SetRel.tauStar (procLTS env) .tau ∧
                PiContracts env Q₁ (C.plug Q')) ∧
              (P', Q') ∈ R) ∧
          (∀ ℓ P'', ℓ ≠ .tau → Step env ℓ P P'' → (∀ b ∈ ℓ.bn, b ∉ P.fn ∪ Q.fn) →
            ∃ (P' Q' : Proc Name Const) (C : StaticCtx Name Const),
              CannotInteractCtx env C P' ∧ CannotInteractCtx env C Q' ∧
              PiWeakBisim env P'' (C.plug P') ∧
              (∃ Q₁, (Q, Q₁) ∈ SetRel.weakStep (procLTS env) .tau ℓ ∧
                PiWeakBisim env Q₁ (C.plug Q')) ∧
              (P', Q') ∈ R)) := by rfl

/-- Unfolding lemma for `IsPiBisimUpToContextExpansionWeakBisim`. -/
@[simp] theorem isPiBisimUpToContextExpansionWeakBisim_iff (env : ConstEnv Name Const)
    (R : SetRel (Proc Name Const) (Proc Name Const)) :
    IsPiBisimUpToContextExpansionWeakBisim env R ↔
      R.IsSymm ∧
        ∀ P Q, (P, Q) ∈ R →
          (∀ P'', Step env .tau P P'' →
            ∃ (P' Q' : Proc Name Const) (C : StaticCtx Name Const),
              CannotInteractCtx env C P' ∧ CannotInteractCtx env C Q' ∧
              PiContracts env P'' (C.plug P') ∧
              (∃ Q₁, (Q, Q₁) ∈ SetRel.tauStar (procLTS env) .tau ∧
                PiContracts env Q₁ (C.plug Q')) ∧
              (P', Q') ∈ R) ∧
          (∀ ℓ P'', ℓ ≠ .tau → Step env ℓ P P'' → (∀ b ∈ ℓ.bn, b ∉ P.fn ∪ Q.fn) →
            ∃ (P' Q' : Proc Name Const) (C : StaticCtx Name Const),
              CannotInteractCtx env C P' ∧ CannotInteractCtx env C Q' ∧
              PiWeakBisim env P'' (C.plug P') ∧
              (∃ Q₁, (Q, Q₁) ∈ SetRel.weakStep (procLTS env) .tau ℓ ∧
                PiWeakBisim env Q₁ (C.plug Q')) ∧
              (P', Q') ∈ R) := Iff.rfl

/-- Every fresh-binder strong bisimulation is a bisimulation up-to static context and `(contr, ≈)`
with non-interaction. -/
theorem IsPiStrongBisimulation.isPiBisimUpToContextExpansionWeakBisim
    {R : SetRel (Proc Name Const) (Proc Name Const)} (hR : IsPiStrongBisimulation env R) :
    IsPiBisimUpToContextExpansionWeakBisim env R := by
  rw [isPiBisimUpToContextExpansionWeakBisim_iff]
  refine ⟨((isPiStrongBisimulation_iff env R).mp hR).1, fun P Q hPQ => ⟨fun P'' hs => ?_,
    fun ℓ P'' _ hs hfr => ?_⟩⟩
  · obtain ⟨Q', hQ', hR'⟩ := hR.step hPQ hs (by simp)
    exact ⟨P'', Q', StaticCtx.id, cannotInteractCtx_id env P'', cannotInteractCtx_id env Q',
      piContracts_staticCtx_id env P'',
      ⟨Q', SetRel.tauStar_single ((mem_procLTS_iff ..).mpr hQ'),
        piContracts_staticCtx_id env Q'⟩, hR'⟩
  · obtain ⟨Q', hQ', hR'⟩ :=
      hR.step hPQ hs (fun b hb hm => hfr b hb (Finset.mem_union_right _ hm))
    exact ⟨P'', Q', StaticCtx.id, cannotInteractCtx_id env P'', cannotInteractCtx_id env Q',
      (piContracts_staticCtx_id env P'').piWeakBisim,
      ⟨Q', SetRel.strictWeakStep_subset_weakStep _ _ _
        (SetRel.mem_strictWeakStep_of_step Action.tau ((mem_procLTS_iff ..).mpr hQ')),
        (piContracts_staticCtx_id env Q').piWeakBisim⟩, hR'⟩

private theorem tau_step_upToContextExpansionWeakBisim [Infinite Name] (henv : env.IsClosed)
    {R : SetRel (Proc Name Const) (Proc Name Const)}
    (hR : IsPiBisimUpToContextExpansionWeakBisim env R)
    {C : NestedStaticCtx Name Const} {P Q W : Proc Name Const} (hPQ : (P, Q) ∈ R)
    (hciP : SemCannotInteractNestedCtx env C P) (hciQ : SemCannotInteractNestedCtx env C Q)
    (hs : Step env .tau (C.plug P) W) :
    ∃ (P' Q' : Proc Name Const) (C' : NestedStaticCtx Name Const),
      SemCannotInteractNestedCtx env C' P' ∧ SemCannotInteractNestedCtx env C' Q' ∧
      PiContracts env W (C'.plug P') ∧
      (∃ W₂, (C.plug Q, W₂) ∈ SetRel.tauStar (procLTS env) .tau ∧
        PiContracts env W₂ (C'.plug Q')) ∧ (P', Q') ∈ R := by
  rcases nestedCtx_tau_step_pair henv hciP hciQ hs with
    ⟨C', hWα, hC'P, hC'Q, W', hW', hW'α⟩ | ⟨P'', hP'', hWα, hCP''⟩
  · exact ⟨P, Q, C', hC'P, hC'Q, hWα.piContracts env,
      ⟨W', SetRel.tauStar_single ((mem_procLTS_iff ..).mpr hW'), hW'α.piContracts env⟩, hPQ⟩
  · obtain ⟨P', Q', D, hDP', hDQ', hP''c, ⟨Q₁, hQ₁τ, hQ₁c⟩, hR'⟩ :=
      (((isPiBisimUpToContextExpansionWeakBisim_iff env R).mp hR).2 P Q hPQ).1 P'' hP''
    let C' : NestedStaticCtx Name Const := C.comp (.ofStaticCtx D)
    have hciP' : SemCannotInteractNestedCtx env C' P' :=
      (SemCannotInteractNestedCtx.comp C (.ofStaticCtx D) P').mpr
        ⟨by simpa using hCP''.of_piWeakBisim henv hP''c.piWeakBisim,
          SemCannotInteractNestedCtx.of_staticCtx henv hDP'⟩
    have hciQ' : SemCannotInteractNestedCtx env C' Q' :=
      (SemCannotInteractNestedCtx.comp C (.ofStaticCtx D) Q').mpr
        ⟨by simpa using (semCannotInteractNestedCtx_of_tauStar hciQ hQ₁τ).of_piWeakBisim henv
              hQ₁c.piWeakBisim,
          SemCannotInteractNestedCtx.of_staticCtx henv hDQ'⟩
    refine ⟨P', Q', C', hciP', hciQ', ?_, ⟨C.plug Q₁, tauStar_nestedStaticCtx C hQ₁τ, ?_⟩, hR'⟩
    · rw [show C'.plug P' = C.plug (D.plug P') by simp [C']]
      exact (hWα.piContracts env).trans henv (PiContracts.nestedStaticCtx henv C hP''c)
    · rw [show C'.plug Q' = C.plug (D.plug Q') by simp [C']]
      exact PiContracts.nestedStaticCtx henv C hQ₁c

/-- Closure under multi-step silent reductions for a bisimulation up-to static context and
`(contr, ≈)` inside a non-interacting nested static context. -/
theorem IsPiBisimUpToContextExpansionWeakBisim.tauStar_closed [Infinite Name] (henv : env.IsClosed)
    {R : SetRel (Proc Name Const) (Proc Name Const)}
    (hR : IsPiBisimUpToContextExpansionWeakBisim env R)
    {C : NestedStaticCtx Name Const} {P Q W : Proc Name Const} (hPQ : (P, Q) ∈ R)
    (hciP : SemCannotInteractNestedCtx env C P) (hciQ : SemCannotInteractNestedCtx env C Q)
    (hτ : (C.plug P, W) ∈ SetRel.tauStar (procLTS env) .tau) :
    ∃ (P' Q' : Proc Name Const) (C' : NestedStaticCtx Name Const),
      SemCannotInteractNestedCtx env C' P' ∧ SemCannotInteractNestedCtx env C' Q' ∧
      PiContracts env W (C'.plug P') ∧
      (∃ W₂, (C.plug Q, W₂) ∈ SetRel.tauStar (procLTS env) .tau ∧
        PiContracts env W₂ (C'.plug Q')) ∧ (P', Q') ∈ R := by
  rw [SetRel.mem_tauStar_iff] at hτ
  induction hτ with
  | refl =>
    exact ⟨P, Q, C, hciP, hciQ, .refl env _,
      ⟨C.plug Q, SetRel.tauStar_refl _ _ _, .refl env _⟩, hPQ⟩
  | @tail X Y _ hs ih =>
    rcases ih with ⟨P₁, Q₁, C₁, hciP₁, hciQ₁, hXc, ⟨W₁, hW₁τ, hW₁c⟩, hR₁⟩
    obtain ⟨U, hUopt, hYUc⟩ := piContracts_step_left hXc ((mem_procLTS_iff ..).mp hs) (by simp)
    rcases SetRel.mem_optStep_iff.mp hUopt with hUstep | ⟨_, rfl⟩
    · obtain ⟨P', Q', C', hciP', hciQ', hUc, ⟨U₂, hU₂τ, hU₂c⟩, hR'⟩ :=
        tau_step_upToContextExpansionWeakBisim henv hR hR₁ hciP₁ hciQ₁
          ((mem_procLTS_iff ..).mp hUstep)
      obtain ⟨W₂, hW₂τ, hW₂c⟩ := piContracts_tauStar_right hW₁c hU₂τ
      exact ⟨P', Q', C', hciP', hciQ', hYUc.trans henv hUc,
        ⟨W₂, SetRel.tauStar_trans hW₁τ hW₂τ, hW₂c.trans henv hU₂c⟩, hR'⟩
    · exact ⟨P₁, Q₁, C₁, hciP₁, hciQ₁, hYUc, ⟨W₁, hW₁τ, hW₁c⟩, hR₁⟩

/-- Specialization of `tauStar_closed` to a flat static context satisfying syntactic
non-interaction. -/
theorem IsPiBisimUpToContextExpansionWeakBisim.tauStar_of_staticCtx
    [Infinite Name] (henv : env.IsClosed)
    {R : SetRel (Proc Name Const) (Proc Name Const)}
    (hR : IsPiBisimUpToContextExpansionWeakBisim env R)
    {C : StaticCtx Name Const} {P Q W : Proc Name Const} (hPQ : (P, Q) ∈ R)
    (hciP : CannotInteractCtx env C P) (hciQ : CannotInteractCtx env C Q)
    (hτ : (C.plug P, W) ∈ SetRel.tauStar (procLTS env) .tau) :
    ∃ (P' Q' : Proc Name Const) (C' : NestedStaticCtx Name Const),
      SemCannotInteractNestedCtx env C' P' ∧ SemCannotInteractNestedCtx env C' Q' ∧
      PiContracts env W (C'.plug P') ∧
      (∃ W₂, (C.plug Q, W₂) ∈ SetRel.tauStar (procLTS env) .tau ∧
        PiContracts env W₂ (C'.plug Q')) ∧ (P', Q') ∈ R := by
  simpa [NestedStaticCtx.plug_ofStaticCtx] using
    hR.tauStar_closed henv (C := .ofStaticCtx C) hPQ
      (SemCannotInteractNestedCtx.of_staticCtx henv hciP)
      (SemCannotInteractNestedCtx.of_staticCtx henv hciQ)
      (by simpa [NestedStaticCtx.plug_ofStaticCtx] using hτ)

private theorem visible_closed_finish [Infinite Name] (henv : env.IsClosed)
    {R : SetRel (Proc Name Const) (Proc Name Const)}
    (hR : IsPiBisimUpToContextExpansionWeakBisim env R)
    {ℓ : Action Name} (hℓ : ℓ ≠ .tau) {σ : Equiv.Perm Name}
    {C C₂ : NestedStaticCtx Name Const} {P₂ Q₂ Q W₂ W U₂ : Proc Name Const}
    (hR₂ : (P₂, Q₂) ∈ R)
    (hciP₂ : SemCannotInteractNestedCtx env C₂ P₂) (hciQ₂ : SemCannotInteractNestedCtx env C₂ Q₂)
    (hW₂w : PiWeakBisim env (W₂.perm σ) (C₂.plug P₂))
    (hU₂step : (C.plug Q, U₂) ∈ SetRel.weakStep (procLTS env) .tau (ℓ.perm σ))
    (hU₂w : PiWeakBisim env U₂ (C₂.plug Q₂))
    (hpost : (W₂, W) ∈ SetRel.tauStar (procLTS env) .tau)
    (hfixQ : ∀ x ∈ (C.plug Q).fn, σ x = x) :
    ∃ (P' Q' : Proc Name Const) (π : Equiv.Perm Name) (C' : NestedStaticCtx Name Const),
      SemCannotInteractNestedCtx env C' (P'.perm π) ∧
      SemCannotInteractNestedCtx env C' (Q'.perm π) ∧
      PiWeakBisim env W (C'.plug (P'.perm π)) ∧
      (∃ W₃, (C.plug Q, W₃) ∈ SetRel.weakStep (procLTS env) .tau ℓ ∧
        PiWeakBisim env W₃ (C'.plug (Q'.perm π))) ∧ (P', Q') ∈ R := by
  obtain ⟨Z₁, hZ₁τ, hWw⟩ := piWeakBisim_tauStar hW₂w (tauStar_procLTS_perm henv σ hpost)
  obtain ⟨P₃, Q₃, C₃, hciP₃, hciQ₃, hZ₁c, ⟨Z₂, hZ₂τ, hZ₂c⟩, hR₃⟩ :=
    hR.tauStar_closed henv hR₂ hciP₂ hciQ₂ hZ₁τ
  obtain ⟨U₃, hU₃τ, hZ₂U₃⟩ := piWeakBisim_tauStar hU₂w.symm hZ₂τ
  have hU₃step : (C.plug Q, U₃) ∈ SetRel.weakStep (procLTS env) .tau (ℓ.perm σ) := by
    rcases SetRel.mem_weakStep_iff.mp hU₂step with ⟨A, B, ha, hb, hc⟩
    exact SetRel.mem_weakStep_iff.mpr ⟨A, B, ha, hb, SetRel.tauStar_trans hc hU₃τ⟩
  have hU₃p : ((C.plug Q).perm σ⁻¹, U₃.perm σ⁻¹) ∈ SetRel.weakStep (procLTS env) .tau ℓ := by
    have hp := weakStep_procLTS_perm henv σ⁻¹ hU₃step; rwa [Action.perm_inv_perm] at hp
  have hstepQ : (C.plug Q, U₃.perm σ⁻¹) ∈ SetRel.weakStep (procLTS env) .tau ℓ :=
    weakStep_of_equivAlpha_of_ne hℓ (Proc.EquivAlpha.perm_of_eqOn_fn (eqOn_inv hfixQ)).symm hU₃p
  refine ⟨P₃, Q₃, σ⁻¹, C₃.perm σ⁻¹, hciP₃.perm henv σ⁻¹, hciQ₃.perm henv σ⁻¹, ?_,
    ⟨U₃.perm σ⁻¹, hstepQ, ?_⟩, hR₃⟩
  · have hp := PiWeakBisim.perm henv σ⁻¹ (hWw.trans henv hZ₁c.piWeakBisim)
    rwa [Proc.perm_inv_perm, ← NestedStaticCtx.plug_perm] at hp
  · have hp := PiWeakBisim.perm henv σ⁻¹ (hZ₂U₃.symm.trans henv hZ₂c.piWeakBisim)
    rwa [← NestedStaticCtx.plug_perm] at hp

/-- Closure under weak visible transitions for a bisimulation up-to static context and `(contr, ≈)`
inside a non-interacting nested static context. -/
theorem IsPiBisimUpToContextExpansionWeakBisim.visible_closed
    [Infinite Name] (henv : env.IsClosed)
    {R : SetRel (Proc Name Const) (Proc Name Const)}
    (hR : IsPiBisimUpToContextExpansionWeakBisim env R)
    {ℓ : Action Name} (hℓ : ℓ ≠ .tau)
    {C : NestedStaticCtx Name Const} {P Q W : Proc Name Const} (hPQ : (P, Q) ∈ R)
    (hciP : SemCannotInteractNestedCtx env C P) (hciQ : SemCannotInteractNestedCtx env C Q)
    (hstep : (C.plug P, W) ∈ SetRel.weakStep (procLTS env) .tau ℓ)
    (hfr : ∀ b ∈ ℓ.bn, b ∉ (C.plug Q).fn) :
    ∃ (P' Q' : Proc Name Const) (π : Equiv.Perm Name) (C' : NestedStaticCtx Name Const),
      SemCannotInteractNestedCtx env C' (P'.perm π) ∧
      SemCannotInteractNestedCtx env C' (Q'.perm π) ∧
      PiWeakBisim env W (C'.plug (P'.perm π)) ∧
      (∃ W₂, (C.plug Q, W₂) ∈ SetRel.weakStep (procLTS env) .tau ℓ ∧
        PiWeakBisim env W₂ (C'.plug (Q'.perm π))) ∧ (P', Q') ∈ R := by
  rw [← SetRel.strictWeakStep_eq_weakStep_of_ne (procLTS env) hℓ] at hstep
  rcases SetRel.mem_strictWeakStep_iff.mp hstep with ⟨W₁, W₂, hpre, hs, hpost⟩
  obtain ⟨P₁, Q₁, C₁, hciP₁, hciQ₁, hW₁c, ⟨U₁, hU₁τ, hU₁c⟩, hR₁⟩ :=
    hR.tauStar_closed henv hPQ hciP hciQ hpre
  let F : Finset Name := (C.plug Q).fn
  let T : Finset Name := F ∪ C₁.fn ∪ C₁.boundNames.toFinset ∪ P₁.fn ∪ Q₁.fn
  obtain ⟨σ, _, hfixQ, _, hs', hfresh⟩ :=
    step_fresh_bn_avoid henv ((mem_procLTS_iff ..).mp hs) F T hfr
  set ℓ₁ : Action Name := ℓ.perm σ
  have hℓ₁ : ℓ₁ ≠ .tau := perm_ne_tau hℓ σ
  have hfrC₁P₁ : ∀ b ∈ ℓ₁.bn, b ∉ (C₁.plug P₁).fn := fun b hb hm => by
    rw [NestedStaticCtx.fn_plug, Finset.mem_union, Finset.mem_sdiff] at hm
    exact hm.elim
      (fun h1 => hfresh b hb (by simp only [T, Finset.mem_union]; tauto))
      (fun h2 => hfresh b hb (by simp only [T, Finset.mem_union]; tauto))
  have hfrU₁ : ∀ b ∈ ℓ₁.bn, b ∉ U₁.fn := fun b hb hm => by
    have hF : b ∈ F := fn_subset_of_tauStar henv hU₁τ hm
    exact hfresh b hb (by simp only [T, Finset.mem_union]; tauto)
  obtain ⟨V₁, hV₁opt, hW₂V₁c⟩ := piContracts_step_left hW₁c hs' hfrC₁P₁
  rcases SetRel.mem_optStep_iff.mp hV₁opt with hV₁step | ⟨hcontra, _⟩
  · have hfrC₁ : ∀ b ∈ ℓ₁.bn, b ∉ C₁.fn :=
      fun b hb hm => hfresh b hb (by simp only [T, Finset.mem_union]; tauto)
    have hfrB₁ : ∀ b ∈ ℓ₁.bn, b ∉ C₁.boundNames := fun b hb hm => by
      have hm' : b ∈ C₁.boundNames.toFinset := List.mem_toFinset.mpr hm
      exact hfresh b hb (by simp only [T, Finset.mem_union]; tauto)
    have hfrP₁ : ∀ b ∈ ℓ₁.bn, b ∉ P₁.fn :=
      fun b hb hm => hfresh b hb (by simp only [T, Finset.mem_union]; tauto)
    have hfrQ₁ : ∀ b ∈ ℓ₁.bn, b ∉ Q₁.fn :=
      fun b hb hm => hfresh b hb (by simp only [T, Finset.mem_union]; tauto)
    rcases nestedCtx_visible_step_pair henv hℓ₁ hciP₁ hciQ₁
        ((mem_procLTS_iff ..).mp hV₁step) hfrC₁ hfrB₁ hfrP₁ hfrQ₁ with
      ⟨C₂, hV₁α, hciP₂, hciQ₂, V₂, hV₂, hV₂α⟩ | ⟨P₁'', hres, hP₁'', hV₁α, hC₁P₁''⟩
    · obtain ⟨U₂, hU₂str, hU₂c⟩ := piContracts_step_right hU₁c hV₂ hfrU₁
      have hU₂step : (C.plug Q, U₂) ∈ SetRel.weakStep (procLTS env) .tau ℓ₁ := by
        rcases SetRel.mem_strictWeakStep_iff.mp hU₂str with ⟨A, B, ha, hb, hc⟩
        exact SetRel.strictWeakStep_subset_weakStep _ _ _
          (SetRel.mem_strictWeakStep_iff.mpr ⟨A, B, SetRel.tauStar_trans hU₁τ ha, hb, hc⟩)
      exact visible_closed_finish henv hR hℓ hR₁ hciP₂ hciQ₂
        (hW₂V₁c.piWeakBisim.trans henv (hV₁α.piWeakBisim env)) hU₂step
        (hU₂c.piWeakBisim.trans henv (hV₂α.piWeakBisim env)) hpost hfixQ
    · obtain ⟨P₂, Q₂, D, hDP₂, hDQ₂, hP₁''w, ⟨Q₁', hQ₁'w, hQ₁'wb⟩, hR₂⟩ :=
        (((isPiBisimUpToContextExpansionWeakBisim_iff env R).mp hR).2 P₁ Q₁ hR₁).2 ℓ₁ P₁'' hℓ₁
          hP₁'' (fun b hb hm => (Finset.mem_union.mp hm).elim (hfrP₁ b hb) (hfrQ₁ b hb))
      let C₂ : NestedStaticCtx Name Const := C₁.comp (.ofStaticCtx D)
      have hciP₂ : SemCannotInteractNestedCtx env C₂ P₂ :=
        (SemCannotInteractNestedCtx.comp C₁ (.ofStaticCtx D) P₂).mpr
          ⟨by simpa using hC₁P₁''.of_piWeakBisim henv hP₁''w,
            SemCannotInteractNestedCtx.of_staticCtx henv hDP₂⟩
      have hciQ₂ : SemCannotInteractNestedCtx env C₂ Q₂ :=
        (SemCannotInteractNestedCtx.comp C₁ (.ofStaticCtx D) Q₂).mpr
          ⟨by simpa using
                (semCannotInteractNestedCtx_of_weakStep henv hciQ₁ hQ₁'w hres hfrC₁).of_piWeakBisim
                  henv hQ₁'wb,
            SemCannotInteractNestedCtx.of_staticCtx henv hDQ₂⟩
      have hC₁Q₁str : (C₁.plug Q₁, C₁.plug Q₁') ∈ SetRel.strictWeakStep (procLTS env) .tau ℓ₁ :=
        strictWeakStep_nestedStaticCtx C₁
          ((SetRel.strictWeakStep_eq_weakStep_of_ne (procLTS env) hℓ₁).symm ▸ hQ₁'w) hres hfrC₁
      obtain ⟨U₂, hU₂str, hU₂c⟩ := piContracts_strictWeakStep_right henv hU₁c hC₁Q₁str hfrU₁
      have hU₂step : (C.plug Q, U₂) ∈ SetRel.weakStep (procLTS env) .tau ℓ₁ := by
        rcases SetRel.mem_strictWeakStep_iff.mp hU₂str with ⟨A, B, ha, hb, hc⟩
        exact SetRel.strictWeakStep_subset_weakStep _ _ _
          (SetRel.mem_strictWeakStep_iff.mpr ⟨A, B, SetRel.tauStar_trans hU₁τ ha, hb, hc⟩)
      have hW₂w : PiWeakBisim env (W₂.perm σ) (C₂.plug P₂) := by
        rw [show C₂.plug P₂ = C₁.plug (D.plug P₂) by simp [C₂]]
        exact (hW₂V₁c.piWeakBisim.trans henv (hV₁α.piWeakBisim env)).trans henv
          (PiWeakBisim.nestedStaticCtx henv C₁ hP₁''w)
      have hU₂w : PiWeakBisim env U₂ (C₂.plug Q₂) := by
        rw [show C₂.plug Q₂ = C₁.plug (D.plug Q₂) by simp [C₂]]
        exact hU₂c.piWeakBisim.trans henv (PiWeakBisim.nestedStaticCtx henv C₁ hQ₁'wb)
      exact visible_closed_finish henv hR hℓ hR₂ hciP₂ hciQ₂ hW₂w hU₂step hU₂w hpost hfixQ
  · exact (hℓ₁ hcontra).elim

/-- Specialization of `visible_closed` to a flat static context satisfying syntactic
non-interaction. -/
theorem IsPiBisimUpToContextExpansionWeakBisim.visible_of_staticCtx
    [Infinite Name] (henv : env.IsClosed)
    {R : SetRel (Proc Name Const) (Proc Name Const)}
    (hR : IsPiBisimUpToContextExpansionWeakBisim env R)
    {ℓ : Action Name} (hℓ : ℓ ≠ .tau)
    {C : StaticCtx Name Const} {P Q W : Proc Name Const} (hPQ : (P, Q) ∈ R)
    (hciP : CannotInteractCtx env C P) (hciQ : CannotInteractCtx env C Q)
    (hstep : (C.plug P, W) ∈ SetRel.weakStep (procLTS env) .tau ℓ)
    (hfr : ∀ b ∈ ℓ.bn, b ∉ (C.plug Q).fn) :
    ∃ (P' Q' : Proc Name Const) (π : Equiv.Perm Name) (C' : NestedStaticCtx Name Const),
      SemCannotInteractNestedCtx env C' (P'.perm π) ∧
      SemCannotInteractNestedCtx env C' (Q'.perm π) ∧
      PiWeakBisim env W (C'.plug (P'.perm π)) ∧
      (∃ W₂, (C.plug Q, W₂) ∈ SetRel.weakStep (procLTS env) .tau ℓ ∧
        PiWeakBisim env W₂ (C'.plug (Q'.perm π))) ∧ (P', Q') ∈ R := by
  simpa [NestedStaticCtx.plug_ofStaticCtx] using
    hR.visible_closed henv hℓ (C := .ofStaticCtx C) hPQ
      (SemCannotInteractNestedCtx.of_staticCtx henv hciP)
      (SemCannotInteractNestedCtx.of_staticCtx henv hciQ)
      (by simpa [NestedStaticCtx.plug_ofStaticCtx] using hstep)
      (by simpa [NestedStaticCtx.plug_ofStaticCtx] using hfr)

/-- Soundness of the repaired bisimulation up-to static context and `(contr, ≈)` with syntactic
non-interaction under a closed environment. -/
theorem IsPiBisimUpToContextExpansionWeakBisim.subset_piWeakBisim
    [Infinite Name] (henv : env.IsClosed)
    {R : SetRel (Proc Name Const) (Proc Name Const)}
    (hR : IsPiBisimUpToContextExpansionWeakBisim env R) :
    R ⊆ {p | PiWeakBisim env p.1 p.2} := by
  let S : SetRel (Proc Name Const) (Proc Name Const) :=
    {p | ∃ (π : Equiv.Perm Name) (C : NestedStaticCtx Name Const) (P Q : Proc Name Const),
      SemCannotInteractNestedCtx env C (P.perm π) ∧
      SemCannotInteractNestedCtx env C (Q.perm π) ∧
      PiWeakBisim env p.1 (C.plug (P.perm π)) ∧
      PiWeakBisim env p.2 (C.plug (Q.perm π)) ∧ (P, Q) ∈ R}
  have hS : IsPiWeakBisimulation env S := by
    rw [isPiWeakBisimulation_iff]
    refine ⟨⟨by
      rintro X Y ⟨π, C, P, Q, hciP, hciQ, hX, hY, hPQ⟩
      exact ⟨π, C, Q, P, hciQ, hciP, hY, hX,
        ((isPiBisimUpToContextExpansionWeakBisim_iff env R).mp hR).1.symm _ _ hPQ⟩⟩, ?_⟩
    rintro X Y ⟨π, C, P, Q, hciP, hciQ, hX, hY, hPQ⟩ μ X' hs hfrY
    have hciP' : SemCannotInteractNestedCtx env (C.perm π⁻¹) P := by
      have hp := hciP.perm henv π⁻¹; rwa [Proc.perm_inv_perm] at hp
    have hciQ' : SemCannotInteractNestedCtx env (C.perm π⁻¹) Q := by
      have hp := hciQ.perm henv π⁻¹; rwa [Proc.perm_inv_perm] at hp
    by_cases hμ : μ = .tau
    · subst hμ
      obtain ⟨W, hWstep, hX'w⟩ := piWeakBisim_step hX hs (by simp)
      have hWτ : ((C.perm π⁻¹).plug P, W.perm π⁻¹) ∈ SetRel.tauStar (procLTS env) .tau := by
        have hp := tauStar_procLTS_perm henv π⁻¹ (SetRel.mem_weakStep_tau_iff.mp hWstep)
        rwa [plug_perm_inv] at hp
      obtain ⟨P', Q', C', hciP'', hciQ'', hWc, ⟨W₂, hW₂τ, hW₂c⟩, hR'⟩ :=
        hR.tauStar_closed henv hPQ hciP' hciQ' hWτ
      have hW₂τ' : (C.plug (Q.perm π), W₂.perm π) ∈ SetRel.tauStar (procLTS env) .tau := by
        have hp := tauStar_procLTS_perm henv π hW₂τ
        rwa [plug_perm_inv_right] at hp
      obtain ⟨Y', hY'τ, hW₂Y'⟩ := piWeakBisim_tauStar hY.symm hW₂τ'
      have hWw : PiWeakBisim env W ((C'.perm π).plug (P'.perm π)) := by
        have hp := PiWeakBisim.perm henv π hWc.piWeakBisim
        rwa [Proc.perm_perm_inv, ← NestedStaticCtx.plug_perm] at hp
      have hW₂w : PiWeakBisim env (W₂.perm π) ((C'.perm π).plug (Q'.perm π)) := by
        have hp := PiWeakBisim.perm henv π hW₂c.piWeakBisim
        rwa [← NestedStaticCtx.plug_perm] at hp
      exact ⟨Y', SetRel.mem_weakStep_tau_iff.mpr hY'τ, π, C'.perm π, P', Q',
        hciP''.perm henv π, hciQ''.perm henv π,
        hX'w.trans henv hWw, hW₂Y'.symm.trans henv hW₂w, hR'⟩
    · let T : Finset Name := Y.fn ∪ (C.plug (P.perm π)).fn ∪ (C.plug (Q.perm π)).fn
      obtain ⟨σ, _, hfixY, _, hs', hfresh⟩ := step_fresh_bn_avoid henv hs Y.fn T hfrY
      set μ₁ : Action Name := μ.perm σ
      have hμ₁ : μ₁ ≠ .tau := perm_ne_tau hμ σ
      obtain ⟨W, hWstep, hX'w⟩ := piWeakBisim_step hX hs'
        (fun b hb hm => hfresh b hb (by simp only [T, Finset.mem_union]; tauto))
      have hWstep' :
          ((C.perm π⁻¹).plug P, W.perm π⁻¹) ∈ SetRel.weakStep (procLTS env) .tau (μ₁.perm π⁻¹) := by
        have hp := weakStep_procLTS_perm henv π⁻¹ hWstep
        rwa [plug_perm_inv] at hp
      have hfrCQ' : ∀ b ∈ (μ₁.perm π⁻¹).bn, b ∉ ((C.perm π⁻¹).plug Q).fn := fun b hb hm => by
        rw [Action.perm_bn, List.mem_map] at hb; rcases hb with ⟨d, hd, rfl⟩
        have hm' : π⁻¹ d ∈ ((C.plug (Q.perm π)).perm π⁻¹).fn := by rwa [plug_perm_inv]
        rw [Proc.fn_perm, Finset.mem_image] at hm'; rcases hm' with ⟨e, he, hEq⟩
        have hdQ : d ∈ (C.plug (Q.perm π)).fn := π⁻¹.injective hEq ▸ he
        exact hfresh d hd (by simp only [T, Finset.mem_union]; tauto)
      obtain ⟨P', Q', τ, C', hciP'', hciQ'', hWw, ⟨W₂, hW₂step, hW₂w⟩, hR'⟩ :=
        hR.visible_closed henv (perm_ne_tau hμ₁ π⁻¹) hPQ hciP' hciQ' hWstep' hfrCQ'
      have hW₂step' : (C.plug (Q.perm π), W₂.perm π) ∈ SetRel.weakStep (procLTS env) .tau μ₁ := by
        have hp := weakStep_procLTS_perm henv π hW₂step
        rwa [Action.perm_perm_inv, plug_perm_inv_right] at hp
      obtain ⟨Y', hY'step, hW₂Y'⟩ := piWeakBisim_weakStep henv hY.symm hW₂step'
        (fun b hb hm => hfresh b hb (by simp only [T, Finset.mem_union]; tauto))
      have hY'p : (Y.perm σ⁻¹, Y'.perm σ⁻¹) ∈ SetRel.weakStep (procLTS env) .tau μ := by
        have hp := weakStep_procLTS_perm henv σ⁻¹ hY'step; rwa [Action.perm_inv_perm] at hp
      have hstepY : (Y, Y'.perm σ⁻¹) ∈ SetRel.weakStep (procLTS env) .tau μ :=
        weakStep_of_equivAlpha_of_ne hμ (Proc.EquivAlpha.perm_of_eqOn_fn (eqOn_inv hfixY)).symm hY'p
      have hWw' : PiWeakBisim env W ((C'.perm π).plug (P'.perm (π * τ))) := by
        have hp := PiWeakBisim.perm henv π hWw
        rwa [Proc.perm_perm_inv, ← NestedStaticCtx.plug_perm, Proc.perm_mul] at hp
      have hW₂w' : PiWeakBisim env (W₂.perm π) ((C'.perm π).plug (Q'.perm (π * τ))) := by
        have hp := PiWeakBisim.perm henv π hW₂w
        rwa [← NestedStaticCtx.plug_perm, Proc.perm_mul] at hp
      have hX'fin :
          PiWeakBisim env X' (((C'.perm π).perm σ⁻¹).plug (P'.perm (σ⁻¹ * (π * τ)))) := by
        have hp := PiWeakBisim.perm henv σ⁻¹ (hX'w.trans henv hWw')
        rwa [Proc.perm_inv_perm, ← NestedStaticCtx.plug_perm, Proc.perm_mul] at hp
      have hY'fin :
          PiWeakBisim env (Y'.perm σ⁻¹)
            (((C'.perm π).perm σ⁻¹).plug (Q'.perm (σ⁻¹ * (π * τ)))) := by
        have hp := PiWeakBisim.perm henv σ⁻¹ (hW₂Y'.symm.trans henv hW₂w')
        rwa [← NestedStaticCtx.plug_perm, Proc.perm_mul] at hp
      have hciPfin :
          SemCannotInteractNestedCtx env ((C'.perm π).perm σ⁻¹) (P'.perm (σ⁻¹ * (π * τ))) := by
        have hp := (hciP''.perm henv π).perm henv σ⁻¹
        rwa [Proc.perm_mul, Proc.perm_mul] at hp
      have hciQfin :
          SemCannotInteractNestedCtx env ((C'.perm π).perm σ⁻¹) (Q'.perm (σ⁻¹ * (π * τ))) := by
        have hp := (hciQ''.perm henv π).perm henv σ⁻¹
        rwa [Proc.perm_mul, Proc.perm_mul] at hp
      exact ⟨Y'.perm σ⁻¹, hstepY, σ⁻¹ * (π * τ), (C'.perm π).perm σ⁻¹, P', Q',
        hciPfin, hciQfin, hX'fin, hY'fin, hR'⟩
  rintro ⟨P, Q⟩ hPQ
  exact (piWeakBisim_iff env P Q).mpr ⟨S, hS, 1, .hole, P, Q,
    (semCannotInteractNestedCtx_hole env _).mpr trivial,
    (semCannotInteractNestedCtx_hole env _).mpr trivial,
    by rw [NestedStaticCtx.plug_hole, Proc.perm_one],
    by rw [NestedStaticCtx.plug_hole, Proc.perm_one], hPQ⟩

/-- Pointwise soundness of the repaired bisimulation up-to static context and `(contr, ≈)` with
non-interaction. -/
theorem IsPiBisimUpToContextExpansionWeakBisim.piWeakBisim [Infinite Name] (henv : env.IsClosed)
    {R : SetRel (Proc Name Const) (Proc Name Const)}
    (hR : IsPiBisimUpToContextExpansionWeakBisim env R) {P Q : Proc Name Const}
    (hPQ : (P, Q) ∈ R) : PiWeakBisim env P Q :=
  hR.subset_piWeakBisim henv hPQ

end UpToContextExpansionWeakBisim

end InternalPi

end
