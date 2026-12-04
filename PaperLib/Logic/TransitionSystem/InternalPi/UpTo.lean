module

public import PaperLib.Logic.TransitionSystem.InternalPi.SemanticInteraction
import Mathlib.Data.Finset.Insert

/-!
# Polyadic Internal π-Calculus: Bisimulation Up-To Techniques

This module develops two coinductive up-to proof techniques for fresh-binder weak bisimilarity
(`InternalPi.PiWeakBisim`) in the polyadic internal π-calculus (πI):

- **Bisimulation up-to context and up-to expansion (`InternalPi.IsPiBisimUpToContextExpansion`)**:
  Sangiorgi's up-to static context and up-to contraction (`PiContracts`) technique, proving
  multi-step lifting along well-formed transition paths (`StepSeqWellFormed`,
  `IsPiBisimUpToContextExpansion.step_seq`, `IsPiBisimUpToContextExpansion.step_seq_of_staticCtx`),
  soundness (`IsPiBisimUpToContextExpansion.subset_piWeakBisim`), and inclusion of fresh-binder
  strong bisimulations (`IsPiStrongBisimulation.isPiBisimUpToContextExpansion`).
- **Bisimulation up-to weak bisimilarity (`InternalPi.IsPiBisimUpToWeakBisim`)**:
  Milner's up-to weak bisimilarity technique (`PiWeakBisim`), proving soundness
  (`IsPiBisimUpToWeakBisim.subset_piWeakBisim`) and inclusion of fresh-binder weak bisimulations
  (`IsPiWeakBisimulation.isPiBisimUpToWeakBisim`).

See `PaperLib.Logic.TransitionSystem.InternalPi.UpToContext` for the non-interacting
bisimulation up-to static context and `(contr, ≈)` technique.

## Formalization Notes

None.

All results are proved under standard Lean axioms.
-/

public section

namespace InternalPi

universe u v

/-! ### Private Freshness, Context, and Transfer Helpers -/

section Helpers

variable {Name : Type u} {Const : Type v} [DecidableEq Name] {env : ConstEnv Name Const}

private theorem fn_subset_of_tauStar (henv : env.IsClosed) {P Q : Proc Name Const}
    (h : (P, Q) ∈ SetRel.tauStar (procLTS env) .tau) : Q.fn ⊆ P.fn := by
  rw [SetRel.mem_tauStar_iff] at h
  induction h with
  | refl => exact Finset.Subset.rfl
  | tail _ hs ih => exact (Step.fn_subset_of_tau henv ((mem_procLTS_iff ..).mp hs)).trans ih

private theorem fn_subset_of_weakStep (henv : env.IsClosed) {μ : Action Name}
    {P Q : Proc Name Const} (h : (P, Q) ∈ SetRel.weakStep (procLTS env) .tau μ) :
    Q.fn ⊆ P.fn ∪ μ.bn.toFinset := by
  rcases SetRel.mem_weakStep_iff.mp h with ⟨P₁, P₂, h1, h2, h3⟩
  have h1' := fn_subset_of_tauStar henv h1
  have h3' := fn_subset_of_tauStar henv h3
  rcases SetRel.mem_optStep_iff.mp h2 with hs | ⟨_, rfl⟩
  · exact h3'.trans ((Step.fn_subset henv ((mem_procLTS_iff ..).mp hs)).trans
      (Finset.union_subset_union_left h1'))
  · exact (h3'.trans h1').trans Finset.subset_union_left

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

private theorem mem_fn_perm_of_inv (π : Equiv.Perm Name) {P : Proc Name Const} {d : Name}
    (h : π⁻¹ d ∈ P.fn) : d ∈ (P.perm π).fn := by
  rw [Proc.fn_perm]; exact Finset.mem_image.mpr ⟨π⁻¹ d, h, by simp⟩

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

private def nestedResList (cs : List Name) (C : NestedStaticCtx Name Const) :
    NestedStaticCtx Name Const :=
  cs.foldr NestedStaticCtx.res C

omit [DecidableEq Name] in
private theorem plug_nestedResList (cs : List Name) (C : NestedStaticCtx Name Const)
    (P : Proc Name Const) : (nestedResList cs C).plug P = Proc.resList cs (C.plug P) := by
  induction cs with
  | nil => simp [nestedResList]
  | cons a cs ih => rw [nestedResList, List.foldr_cons, NestedStaticCtx.plug_res,
      Proc.resList_cons, ← nestedResList, ih]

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

private theorem nestedFn_perm (π : Equiv.Perm Name) (C : NestedStaticCtx Name Const) :
    (C.perm π).fn = C.fn.image π := by
  induction C with
  | hole => simp
  | parL R C ih => simp [Proc.fn_perm, Finset.image_union, ih]
  | res a C ih => simp [Finset.image_erase π.injective, ih]

omit [DecidableEq Name] in
private theorem nestedBoundNames_perm (π : Equiv.Perm Name) (C : NestedStaticCtx Name Const) :
    (C.perm π).boundNames = C.boundNames.map π := by
  induction C with
  | hole => simp
  | parL R C ih => simp [ih]
  | res a C ih => simp [ih]

private theorem piContracts_step_left {P Q P' : Proc Name Const} {μ : Action Name}
    (h : PiContracts env P Q) (hs : Step env μ P P') (hfr : ∀ b ∈ μ.bn, b ∉ Q.fn) :
    ∃ Q', (Q, Q') ∈ SetRel.optStep (procLTS env) .tau μ ∧ PiContracts env P' Q' := by
  rcases (piExpands_iff ..).mp ((piContracts_iff ..).mp h) with ⟨E, hE, h1⟩
  obtain ⟨Q', hQ', h2⟩ := hE.step_right h1 hs hfr
  exact ⟨Q', hQ', (piContracts_iff ..).mpr ((piExpands_iff ..).mpr ⟨E, hE, h2⟩)⟩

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

private theorem step_com_fresh [Infinite Name] (henv : env.IsClosed)
    {ν : Action Name} {P P' Q Q' : Proc Name Const}
    (hP : Step env ν P P') (hQ : Step env ν.comp Q Q') (hio : ν.isIO) (S : Finset Name) :
    ∃ (ν' : Action Name) (P'' Q'' : Proc Name Const),
      ν'.isIO ∧ Step env ν' P P'' ∧ Step env ν'.comp Q Q'' ∧
      (∀ b ∈ ν'.bn, b ∉ S) ∧
      (Proc.resList ν.bn (.par P' Q')).EquivAlpha (Proc.resList ν'.bn (.par P'' Q'')) := by
  have hwfP := hP.isWellFormed
  have hwfQ := hQ.isWellFormed
  have hdisj : ∀ b ∈ ν.bn, b ∉ P.fn ∪ Q.fn ∪ ν.fn := by
    intro b hb hmem
    have hP' := ((Action.isWellFormed_iff ν P.fn).mp hwfP).2 b hb
    have hQ' := ((Action.isWellFormed_iff ν.comp Q.fn).mp hwfQ).2 b (by simpa using hb)
    simp only [Finset.mem_union] at hmem
    rcases hmem with (h1 | h2) | h3
    · exact hP'.2 h1
    · exact hQ'.2 h2
    · exact hP'.1 h3
  obtain ⟨τ, hfix, hfresh⟩ :=
    exists_perm_fix_finset_disjoint (P.fn ∪ Q.fn ∪ ν.fn) S hwfP.nodup hdisj
  have hfixP : ∀ x ∈ P.fn, τ x = x := fun x hx => hfix x (by simp [hx])
  have hfixQ : ∀ x ∈ Q.fn, τ x = x := fun x hx => hfix x (by simp [hx])
  have hfixR : ∀ x ∈ (Proc.resList ν.bn (.par P' Q')).fn, τ x = x := by
    intro x hx
    simp only [Proc.fn_resList, Proc.fn_par, Finset.mem_sdiff, Finset.mem_union,
      List.mem_toFinset] at hx
    rcases hx with ⟨h1 | h2, hnb⟩
    · rcases Finset.mem_union.mp (Step.fn_subset henv hP h1) with h' | h'
      · exact hfixP x h'
      · exact (hnb (List.mem_toFinset.mp h')).elim
    · rcases Finset.mem_union.mp (Step.fn_subset henv hQ h2) with h' | h'
      · exact hfixQ x h'
      · exact (hnb (by simpa using List.mem_toFinset.mp h')).elim
  refine ⟨ν.perm τ, P'.perm τ, Q'.perm τ, (Action.perm_isIO τ ν).mpr hio,
    Step.alpha (Proc.EquivAlpha.perm_of_eqOn_fn hfixP).symm (hP.perm henv τ),
    Step.alpha (Proc.EquivAlpha.perm_of_eqOn_fn hfixQ).symm
      (by simpa [Action.perm_comp] using hQ.perm henv τ), ?_, ?_⟩
  · intro y hy; rw [Action.perm_bn, List.mem_map] at hy
    rcases hy with ⟨b, hb, rfl⟩; exact hfresh b hb
  · have hα := (Proc.EquivAlpha.perm_of_eqOn_fn hfixR).symm
    simpa [Proc.perm_resList, Proc.perm_par, Action.perm_bn] using hα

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

end Helpers

/-! ### Bisimulation Up-To Static Context and Contraction -/

section UpToContextExpansion

variable {Name : Type u} {Const : Type v} [DecidableEq Name] {env : ConstEnv Name Const}

/-- Well-formedness of a general action sequence (allowing silent and visible actions) relative to
a finite set of previously free names `F`. -/
def StepSeqWellFormed : List (Action Name) → Finset Name → Prop
  | [], _ => True
  | μ :: ms, F => μ.IsWellFormed F ∧ StepSeqWellFormed ms (F ∪ μ.names)

/-- Definitional expansion of `StepSeqWellFormed`. -/
lemma stepSeqWellFormed_def (ms : List (Action Name)) (F : Finset Name) :
    StepSeqWellFormed ms F =
      match ms with
      | [] => True
      | μ :: rest => μ.IsWellFormed F ∧ StepSeqWellFormed rest (F ∪ μ.names) := by
  cases ms <;> rfl

@[simp] theorem stepSeqWellFormed_nil (F : Finset Name) :
    StepSeqWellFormed ([] : List (Action Name)) F := trivial

@[simp] theorem stepSeqWellFormed_cons (μ : Action Name) (ms : List (Action Name))
    (F : Finset Name) :
    StepSeqWellFormed (μ :: ms) F ↔ μ.IsWellFormed F ∧ StepSeqWellFormed ms (F ∪ μ.names) :=
  Iff.rfl

/-- Antitonicity of `StepSeqWellFormed` in the ambient name set. -/
theorem StepSeqWellFormed.mono {ms : List (Action Name)} {F₁ F₂ : Finset Name}
    (hsub : F₁ ⊆ F₂) (h : StepSeqWellFormed ms F₂) : StepSeqWellFormed ms F₁ := by
  induction ms generalizing F₁ F₂ with
  | nil => exact trivial
  | cons μ rest ih =>
    rcases (stepSeqWellFormed_cons μ rest F₂).mp h with ⟨hμ, hrest⟩
    exact (stepSeqWellFormed_cons μ rest F₁).mpr
      ⟨hμ.mono hsub, ih (Finset.union_subset_union_left hsub) hrest⟩

/-- Every well-formed visible trace is a well-formed action sequence. -/
theorem Trace.IsWellFormed.stepSeqWellFormed {s : Trace Name} {F : Finset Name}
    (h : Trace.IsWellFormed s F) : StepSeqWellFormed s F := by
  induction s generalizing F with
  | nil => exact trivial
  | cons μ rest ih =>
    rcases (Trace.isWellFormed_cons μ rest F).mp h with ⟨_, hμ, hrest⟩
    exact (stepSeqWellFormed_cons μ rest F).mpr ⟨hμ, ih hrest⟩

/-- Sangiorgi's bisimulation up-to static context and up-to contraction (`PiContracts`) in the
internal π-calculus. -/
def IsPiBisimUpToContextExpansion (env : ConstEnv Name Const)
    (R : SetRel (Proc Name Const) (Proc Name Const)) : Prop :=
  R.IsSymm ∧
    ∀ P Q, (P, Q) ∈ R →
      ∀ μ P'', Step env μ P P'' → (∀ b ∈ μ.bn, b ∉ P.fn ∪ Q.fn) →
        ∃ (P' Q' : Proc Name Const) (C : StaticCtx Name Const),
          PiContracts env P'' (C.plug P') ∧
          (∃ Q₁, (Q, Q₁) ∈ SetRel.weakStep (procLTS env) .tau μ ∧
            PiContracts env Q₁ (C.plug Q')) ∧
          (P', Q') ∈ R

/-- Definitional expansion of `IsPiBisimUpToContextExpansion`. -/
lemma isPiBisimUpToContextExpansion_def (env : ConstEnv Name Const)
    (R : SetRel (Proc Name Const) (Proc Name Const)) :
    IsPiBisimUpToContextExpansion env R =
      (R.IsSymm ∧
        ∀ P Q, (P, Q) ∈ R →
          ∀ μ P'', Step env μ P P'' → (∀ b ∈ μ.bn, b ∉ P.fn ∪ Q.fn) →
            ∃ (P' Q' : Proc Name Const) (C : StaticCtx Name Const),
              PiContracts env P'' (C.plug P') ∧
              (∃ Q₁, (Q, Q₁) ∈ SetRel.weakStep (procLTS env) .tau μ ∧
                PiContracts env Q₁ (C.plug Q')) ∧
              (P', Q') ∈ R) := by rfl

/-- Unfolding lemma for `IsPiBisimUpToContextExpansion`. -/
@[simp] theorem isPiBisimUpToContextExpansion_iff (env : ConstEnv Name Const)
    (R : SetRel (Proc Name Const) (Proc Name Const)) :
    IsPiBisimUpToContextExpansion env R ↔
      R.IsSymm ∧
        ∀ P Q, (P, Q) ∈ R →
          ∀ μ P'', Step env μ P P'' → (∀ b ∈ μ.bn, b ∉ P.fn ∪ Q.fn) →
            ∃ (P' Q' : Proc Name Const) (C : StaticCtx Name Const),
              PiContracts env P'' (C.plug P') ∧
              (∃ Q₁, (Q, Q₁) ∈ SetRel.weakStep (procLTS env) .tau μ ∧
                PiContracts env Q₁ (C.plug Q')) ∧
              (P', Q') ∈ R := Iff.rfl

/-- Every fresh-binder strong bisimulation is a bisimulation up-to static context and
contraction. -/
theorem IsPiStrongBisimulation.isPiBisimUpToContextExpansion
    {R : SetRel (Proc Name Const) (Proc Name Const)} (hR : IsPiStrongBisimulation env R) :
    IsPiBisimUpToContextExpansion env R := by
  rw [isPiBisimUpToContextExpansion_iff]
  refine ⟨((isPiStrongBisimulation_iff env R).mp hR).1, fun P Q hPQ μ P'' hs hfr => ?_⟩
  obtain ⟨Q', hQ', hR'⟩ :=
    hR.step hPQ hs (fun b hb hm => hfr b hb (Finset.mem_union_right _ hm))
  exact ⟨P'', Q', StaticCtx.id, piContracts_staticCtx_id env P'',
    ⟨Q', SetRel.strictWeakStep_subset_weakStep _ _ _
      (SetRel.mem_strictWeakStep_of_step Action.tau ((mem_procLTS_iff ..).mpr hQ')),
      piContracts_staticCtx_id env Q'⟩, hR'⟩

private theorem nestedStaticCtx_step_upToContextExpansion [Infinite Name] (henv : env.IsClosed)
    {R : SetRel (Proc Name Const) (Proc Name Const)}
    (hR : IsPiBisimUpToContextExpansion env R)
    {C : NestedStaticCtx Name Const} {P Q W : Proc Name Const} {μ : Action Name}
    (hPQ : (P, Q) ∈ R) (hs : Step env μ (C.plug P) W)
    (hfrC : ∀ b ∈ μ.bn, b ∉ C.fn) (hfrB : ∀ b ∈ μ.bn, b ∉ C.boundNames)
    (hfrPQ : ∀ b ∈ μ.bn, b ∉ P.fn ∪ Q.fn) :
    ∃ (P' Q' : Proc Name Const) (C' : NestedStaticCtx Name Const),
      PiContracts env W (C'.plug P') ∧
      (∃ W₂, (C.plug Q, W₂) ∈ SetRel.weakStep (procLTS env) .tau μ ∧
        PiContracts env W₂ (C'.plug Q')) ∧
      (P', Q') ∈ R := by
  induction C generalizing μ W with
  | hole =>
    rw [NestedStaticCtx.plug_hole] at hs ⊢
    obtain ⟨P', Q', D, hP', ⟨Q₁, hQ₁, hQ₁c⟩, hR'⟩ :=
      ((isPiBisimUpToContextExpansion_iff env R).mp hR).2 P Q hPQ μ W hs hfrPQ
    exact ⟨P', Q', .ofStaticCtx D, by simpa using hP', ⟨Q₁, hQ₁, by simpa using hQ₁c⟩, hR'⟩
  | parL S C ih =>
    rw [NestedStaticCtx.plug_parL] at hs ⊢
    have hfrS : ∀ b ∈ μ.bn, b ∉ S.fn :=
      fun b hb hm => hfrC b hb (NestedStaticCtx.fn_parL S C ▸ Finset.mem_union_left _ hm)
    have hfrC' : ∀ b ∈ μ.bn, b ∉ C.fn :=
      fun b hb hm => hfrC b hb (NestedStaticCtx.fn_parL S C ▸ Finset.mem_union_right _ hm)
    have hfrB' : ∀ b ∈ μ.bn, b ∉ C.boundNames :=
      fun b hb hm => hfrB b hb (NestedStaticCtx.boundNames_parL S C ▸ hm)
    rcases Step.par_inv hs with
      ⟨S', hS', _, hWα⟩ | ⟨M, hM, _, hWα⟩ | ⟨rfl, ν, S', M, hio, hS', hM, rfl⟩
    · have hfrCQ : ∀ b ∈ μ.bn, b ∉ (C.plug Q).fn := fun b hb hm => by
        rw [NestedStaticCtx.fn_plug, Finset.mem_union, Finset.mem_sdiff] at hm
        exact hm.elim (hfrC' b hb) (fun h2 => hfrPQ b hb (Finset.mem_union_right _ h2.1))
      refine ⟨P, Q, .parL S' C, by rw [NestedStaticCtx.plug_parL]; exact hWα.piContracts env,
        ⟨.par S' (C.plug Q), SetRel.strictWeakStep_subset_weakStep _ _ _
          (SetRel.mem_strictWeakStep_of_step Action.tau
            ((mem_procLTS_iff ..).mpr (Step.parL hS' hfrCQ))),
          by rw [NestedStaticCtx.plug_parL]⟩, hPQ⟩
    · obtain ⟨P', Q', C', hMc, ⟨M₂, hM₂, hM₂c⟩, hR'⟩ := ih hM hfrC' hfrB' hfrPQ
      refine ⟨P', Q', .parL S C',
        by rw [NestedStaticCtx.plug_parL]
           exact (hWα.piContracts env).trans henv (PiContracts.par henv (.refl env S) hMc),
        ⟨.par S M₂, ?_, by rw [NestedStaticCtx.plug_parL]
                           exact PiContracts.par henv (.refl env S) hM₂c⟩, hR'⟩
      simpa using weakStep_nestedStaticCtx (.parL S .hole) hM₂ (by simp) (by simpa using hfrS)
    · obtain ⟨ν', S'', M', hio', hS'', hM', hfresh, hWα⟩ :=
        step_com_fresh henv hS' hM hio (S.fn ∪ C.fn ∪ C.boundNames.toFinset ∪ P.fn ∪ Q.fn)
      have hfrCν : ∀ b ∈ ν'.comp.bn, b ∉ C.fn := fun b hb hm =>
        hfresh b (Action.comp_bn ν' ▸ hb) (by simp [hm])
      have hfrBν : ∀ b ∈ ν'.comp.bn, b ∉ C.boundNames := fun b hb hm =>
        hfresh b (Action.comp_bn ν' ▸ hb) (by simp [hm])
      have hfrPQν : ∀ b ∈ ν'.comp.bn, b ∉ P.fn ∪ Q.fn := fun b hb hm => by
        rw [Action.comp_bn] at hb
        rcases Finset.mem_union.mp hm with h1 | h2
        · exact hfresh b hb (by simp [h1])
        · exact hfresh b hb (by simp [h2])
      obtain ⟨P', Q', C', hM'c, ⟨M₂, hM₂, hM₂c⟩, hR'⟩ := ih hM' hfrCν hfrBν hfrPQν
      have hne : ν'.comp ≠ .tau :=
        (Action.isVisible_iff ν'.comp).mp ((Action.comp_isVisible ν').mpr hio'.isVisible)
      rw [← SetRel.strictWeakStep_eq_weakStep_of_ne (procLTS env) hne] at hM₂
      rcases SetRel.mem_strictWeakStep_iff.mp hM₂ with ⟨A, B, h1, h2, h3⟩
      have hweakQ : (.par S (C.plug Q), Proc.resList ν'.bn (.par S'' M₂)) ∈
          SetRel.weakStep (procLTS env) .tau .tau :=
        SetRel.strictWeakStep_subset_weakStep _ _ _ (SetRel.mem_strictWeakStep_iff.mpr
          ⟨.par S A, Proc.resList ν'.bn (.par S'' B), tauStar_parR h1,
            (mem_procLTS_iff ..).mpr (Step.com hS'' ((mem_procLTS_iff ..).mp h2) hio'),
            tauStar_resList (tauStar_parR h3)⟩)
      refine ⟨P', Q', nestedResList ν'.bn (.parL S'' C'), ?_,
        ⟨Proc.resList ν'.bn (.par S'' M₂), hweakQ, ?_⟩, hR'⟩
      · rw [plug_nestedResList, NestedStaticCtx.plug_parL]
        exact (hWα.piContracts env).trans henv
          (PiContracts.resList henv ν'.bn (PiContracts.par henv (.refl env S'') hM'c))
      · rw [plug_nestedResList, NestedStaticCtx.plug_parL]
        exact PiContracts.resList henv ν'.bn (PiContracts.par henv (.refl env S'') hM₂c)
  | res a C ih =>
    rw [NestedStaticCtx.plug_res] at hs ⊢
    have haμ : a ∉ μ.names := by
      intro ha
      rcases Finset.mem_union.mp (Action.names_def μ ▸ ha) with hfn | hbn
      · have haCP := Step.fn_action_subset henv hs hfn
        rw [Proc.fn_res] at haCP; exact (Finset.mem_erase.mp haCP).1 rfl
      · exact hfrB a (List.mem_toFinset.mp hbn)
          (NestedStaticCtx.boundNames_res a C ▸ List.mem_cons_self ..)
    obtain ⟨M, hM, hWα⟩ := Step.res_inv_of_notMem henv hs haμ
    have hfrC' : ∀ b ∈ μ.bn, b ∉ C.fn := by
      intro b hb hm
      by_cases hba : b = a
      · exact haμ (hba ▸ Action.names_def μ ▸ Finset.mem_union_right _ (List.mem_toFinset.mpr hb))
      · exact hfrC b hb (NestedStaticCtx.fn_res a C ▸ Finset.mem_erase.mpr ⟨hba, hm⟩)
    obtain ⟨P', Q', C', hMc, ⟨M₂, hM₂, hM₂c⟩, hR'⟩ := ih hM hfrC'
      (fun b hb hm => hfrB b hb (NestedStaticCtx.boundNames_res a C ▸ List.mem_cons_of_mem a hm))
      hfrPQ
    refine ⟨P', Q', .res a C',
      by rw [NestedStaticCtx.plug_res]
         exact (hWα.piContracts env).trans henv (PiContracts.res henv a hMc),
      ⟨.res a M₂, ?_, by rw [NestedStaticCtx.plug_res]; exact PiContracts.res henv a hM₂c⟩, hR'⟩
    simpa using weakStep_nestedStaticCtx (.res a .hole) hM₂ (by simpa using haμ) (by simp)

private theorem upToContextExpansion_closure_step [Infinite Name] (henv : env.IsClosed)
    {R : SetRel (Proc Name Const) (Proc Name Const)}
    (hR : IsPiBisimUpToContextExpansion env R)
    {π : Equiv.Perm Name} {C : NestedStaticCtx Name Const} {P Q X Y X' : Proc Name Const}
    {μ : Action Name}
    (hX : PiContracts env X (C.plug (P.perm π)))
    (hY : PiContracts env Y (C.plug (Q.perm π)))
    (hPQ : (P, Q) ∈ R) (hs : Step env μ X X') (hfrY : ∀ b ∈ μ.bn, b ∉ Y.fn) :
    ∃ Y', (Y, Y') ∈ SetRel.weakStep (procLTS env) .tau μ ∧
      ∃ (π' : Equiv.Perm Name) (C' : NestedStaticCtx Name Const) (P' Q' : Proc Name Const),
        PiContracts env X' (C'.plug (P'.perm π')) ∧
        PiContracts env Y' (C'.plug (Q'.perm π')) ∧ (P', Q') ∈ R := by
  by_cases hμ : μ = .tau
  · subst hμ
    obtain ⟨W, hWopt, hX'Wc⟩ := piContracts_step_left hX hs (by simp)
    rcases SetRel.mem_optStep_iff.mp hWopt with hWstep | ⟨_, rfl⟩
    · have hWstep' : Step env .tau ((C.perm π⁻¹).plug P) (W.perm π⁻¹) := by
        have hp := ((mem_procLTS_iff ..).mp hWstep).perm henv π⁻¹
        rwa [Action.perm_tau, plug_perm_inv] at hp
      obtain ⟨P', Q', C', hWc, ⟨W₂, hW₂, hW₂c⟩, hR'⟩ :=
        nestedStaticCtx_step_upToContextExpansion henv hR hPQ hWstep' (by simp) (by simp) (by simp)
      have hWc' : PiContracts env W ((C'.perm π).plug (P'.perm π)) := by
        have hp := PiContracts.perm henv π hWc
        rwa [Proc.perm_perm_inv, ← NestedStaticCtx.plug_perm] at hp
      have hW₂' : (C.plug (Q.perm π), W₂.perm π) ∈ SetRel.weakStep (procLTS env) .tau .tau := by
        have hp := weakStep_procLTS_perm henv π hW₂
        rwa [Action.perm_tau, plug_perm_inv_right] at hp
      have hW₂c' : PiContracts env (W₂.perm π) ((C'.perm π).plug (Q'.perm π)) := by
        have hp := PiContracts.perm henv π hW₂c
        rwa [← NestedStaticCtx.plug_perm] at hp
      rcases SetRel.mem_weakStep_iff_strictWeakStep_or_eq_tau.mp hW₂' with hstr | ⟨_, heq⟩
      · obtain ⟨Y', hY', hY'c⟩ := piContracts_strictWeakStep_right henv hY hstr (by simp)
        exact ⟨Y', SetRel.strictWeakStep_subset_weakStep _ _ _ hY',
          π, C'.perm π, P', Q', hX'Wc.trans henv hWc', hY'c.trans henv hW₂c', hR'⟩
      · exact ⟨Y, SetRel.mem_weakStep_tau_iff.mpr (SetRel.tauStar_refl _ _ Y),
          π, C'.perm π, P', Q', hX'Wc.trans henv hWc', hY.trans henv (heq ▸ hW₂c'), hR'⟩
    · exact ⟨Y, SetRel.mem_weakStep_tau_iff.mpr (SetRel.tauStar_refl _ _ Y),
        π, C, P, Q, hX'Wc, hY, hPQ⟩
  · let T : Finset Name :=
      Y.fn ∪ C.fn ∪ C.boundNames.toFinset ∪ (P.perm π).fn ∪ (Q.perm π).fn
    obtain ⟨σ, _, hfixY, _, hs', hfresh⟩ := step_fresh_bn_avoid henv hs Y.fn T hfrY
    set μ₁ : Action Name := μ.perm σ
    have hμ₁ : μ₁ ≠ .tau := perm_ne_tau hμ σ
    have hfrCP : ∀ b ∈ μ₁.bn, b ∉ (C.plug (P.perm π)).fn := fun b hb hm => by
      rw [NestedStaticCtx.fn_plug, Finset.mem_union, Finset.mem_sdiff] at hm
      exact hm.elim
        (fun h1 => hfresh b hb (by simp only [T, Finset.mem_union]; tauto))
        (fun h2 => hfresh b hb (by simp only [T, Finset.mem_union]; tauto))
    obtain ⟨W, hWopt, hX'Wc⟩ := piContracts_step_left hX hs' hfrCP
    rcases SetRel.mem_optStep_iff.mp hWopt with hWstep | ⟨hcontra, _⟩
    · have hWstep' : Step env (μ₁.perm π⁻¹) ((C.perm π⁻¹).plug P) (W.perm π⁻¹) := by
        have hp := ((mem_procLTS_iff ..).mp hWstep).perm henv π⁻¹
        rwa [plug_perm_inv] at hp
      have hfrC' : ∀ b ∈ (μ₁.perm π⁻¹).bn, b ∉ (C.perm π⁻¹).fn := fun b hb hm => by
        rw [Action.perm_bn, List.mem_map] at hb; rcases hb with ⟨d, hd, rfl⟩
        rw [nestedFn_perm, Finset.mem_image] at hm; rcases hm with ⟨e, he, hEq⟩
        have hdC : d ∈ C.fn := π⁻¹.injective hEq ▸ he
        exact hfresh d hd (by simp only [T, Finset.mem_union]; tauto)
      have hfrB' : ∀ b ∈ (μ₁.perm π⁻¹).bn, b ∉ (C.perm π⁻¹).boundNames := fun b hb hm => by
        rw [Action.perm_bn, List.mem_map] at hb; rcases hb with ⟨d, hd, rfl⟩
        rw [nestedBoundNames_perm, List.mem_map] at hm; rcases hm with ⟨e, he, hEq⟩
        have hdB : d ∈ C.boundNames.toFinset := List.mem_toFinset.mpr (π⁻¹.injective hEq ▸ he)
        exact hfresh d hd (by simp only [T, Finset.mem_union]; tauto)
      have hfrPQ' : ∀ b ∈ (μ₁.perm π⁻¹).bn, b ∉ P.fn ∪ Q.fn := fun b hb hm => by
        rw [Action.perm_bn, List.mem_map] at hb; rcases hb with ⟨d, hd, rfl⟩
        rcases Finset.mem_union.mp hm with h1 | h2
        · have hdP := mem_fn_perm_of_inv π h1
          exact hfresh d hd (by simp only [T, Finset.mem_union]; tauto)
        · have hdQ := mem_fn_perm_of_inv π h2
          exact hfresh d hd (by simp only [T, Finset.mem_union]; tauto)
      obtain ⟨P', Q', C', hWc, ⟨W₂, hW₂, hW₂c⟩, hR'⟩ :=
        nestedStaticCtx_step_upToContextExpansion henv hR hPQ hWstep' hfrC' hfrB' hfrPQ'
      have hWc' : PiContracts env W ((C'.perm π).plug (P'.perm π)) := by
        have hp := PiContracts.perm henv π hWc
        rwa [Proc.perm_perm_inv, ← NestedStaticCtx.plug_perm] at hp
      have hW₂' : (C.plug (Q.perm π), W₂.perm π) ∈ SetRel.weakStep (procLTS env) .tau μ₁ := by
        have hp := weakStep_procLTS_perm henv π hW₂
        rwa [Action.perm_perm_inv, plug_perm_inv_right] at hp
      rw [← SetRel.strictWeakStep_eq_weakStep_of_ne (procLTS env) hμ₁] at hW₂'
      have hW₂c' : PiContracts env (W₂.perm π) ((C'.perm π).plug (Q'.perm π)) := by
        have hp := PiContracts.perm henv π hW₂c
        rwa [← NestedStaticCtx.plug_perm] at hp
      obtain ⟨Y', hY', hY'c⟩ := piContracts_strictWeakStep_right henv hY hW₂'
        (fun b hb hm => hfresh b hb (by simp only [T, Finset.mem_union]; tauto))
      have hY'w : (Y.perm σ⁻¹, Y'.perm σ⁻¹) ∈ SetRel.weakStep (procLTS env) .tau μ := by
        have hp := weakStep_procLTS_perm henv σ⁻¹ (SetRel.strictWeakStep_subset_weakStep _ _ _ hY')
        rwa [Action.perm_inv_perm] at hp
      have hstepY : (Y, Y'.perm σ⁻¹) ∈ SetRel.weakStep (procLTS env) .tau μ :=
        weakStep_of_equivAlpha_of_ne hμ (Proc.EquivAlpha.perm_of_eqOn_fn (eqOn_inv hfixY)).symm hY'w
      have hX'fin : PiContracts env X' (((C'.perm π).perm σ⁻¹).plug (P'.perm (σ⁻¹ * π))) := by
        have hp := PiContracts.perm henv σ⁻¹ (hX'Wc.trans henv hWc')
        rwa [Proc.perm_inv_perm, ← NestedStaticCtx.plug_perm, Proc.perm_mul] at hp
      have hY'fin :
          PiContracts env (Y'.perm σ⁻¹) (((C'.perm π).perm σ⁻¹).plug (Q'.perm (σ⁻¹ * π))) := by
        have hp := PiContracts.perm henv σ⁻¹ (hY'c.trans henv hW₂c')
        rwa [← NestedStaticCtx.plug_perm, Proc.perm_mul] at hp
      exact ⟨Y'.perm σ⁻¹, hstepY, σ⁻¹ * π, (C'.perm π).perm σ⁻¹, P', Q', hX'fin, hY'fin, hR'⟩
    · exact (hμ₁ hcontra).elim

/-- Multi-step lifting of a bisimulation up-to static context and contraction along any
well-formed transition path from a nested static context. -/
theorem IsPiBisimUpToContextExpansion.step_seq [Infinite Name] (henv : env.IsClosed)
    {R : SetRel (Proc Name Const) (Proc Name Const)}
    (hR : IsPiBisimUpToContextExpansion env R)
    {C : NestedStaticCtx Name Const} {P Q W : Proc Name Const} {ms : List (Action Name)}
    (hPQ : (P, Q) ∈ R) (hpath : StepPath env ms (C.plug P) W)
    (hwf : StepSeqWellFormed ms ((C.plug P).fn ∪ (C.plug Q).fn)) :
    ∃ (P' Q' : Proc Name Const) (π : Equiv.Perm Name) (C' : NestedStaticCtx Name Const),
      PiContracts env W (C'.plug (P'.perm π)) ∧
      (∃ W₂, (C.plug Q, W₂) ∈ SetRel.weakWordStep (procLTS env) .tau ms ∧
        PiContracts env W₂ (C'.plug (Q'.perm π))) ∧ (P', Q') ∈ R := by
  have hgen : ∀ (ms : List (Action Name)) (X Y W : Proc Name Const) (π : Equiv.Perm Name)
      (C : NestedStaticCtx Name Const) (P Q : Proc Name Const),
      PiContracts env X (C.plug (P.perm π)) → PiContracts env Y (C.plug (Q.perm π)) →
      (P, Q) ∈ R → StepPath env ms X W → StepSeqWellFormed ms (X.fn ∪ Y.fn) →
      ∃ (P' Q' : Proc Name Const) (π' : Equiv.Perm Name) (C' : NestedStaticCtx Name Const),
        PiContracts env W (C'.plug (P'.perm π')) ∧
        (∃ W₂, (Y, W₂) ∈ SetRel.weakWordStep (procLTS env) .tau ms ∧
          PiContracts env W₂ (C'.plug (Q'.perm π'))) ∧ (P', Q') ∈ R := by
    intro ms
    induction ms with
    | nil =>
      intro X Y W π C P Q hX hY hPQ hpath _
      cases hpath with
      | nil =>
        exact ⟨P, Q, π, C, hX, ⟨Y, SetRel.weakWordStep_nil (procLTS env) .tau ▸
          SetRel.tauStar_refl _ _ Y, hY⟩, hPQ⟩
    | cons μ rest ih =>
      intro X Y W π C P Q hX hY hPQ hpath hwf
      rcases (StepPath.cons_iff μ rest X W).mp hpath with ⟨X₁, hs, hrest⟩
      rcases (stepSeqWellFormed_cons μ rest (X.fn ∪ Y.fn)).mp hwf with ⟨hμwf, hrestwf⟩
      have hfrY : ∀ b ∈ μ.bn, b ∉ Y.fn := fun b hb hm =>
        (((Action.isWellFormed_iff μ _).mp hμwf).2 b hb).2 (Finset.mem_union_right _ hm)
      obtain ⟨Y₁, hY₁, π₁, C₁, P₁, Q₁, hX₁c, hY₁c, hR₁⟩ :=
        upToContextExpansion_closure_step henv hR hX hY hPQ hs hfrY
      have hsub : X₁.fn ∪ Y₁.fn ⊆ X.fn ∪ Y.fn ∪ μ.names := by
        intro x hx
        rcases Finset.mem_union.mp hx with h1 | h2
        · rcases Finset.mem_union.mp (Step.fn_subset henv hs h1) with h' | h'
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ h')
          · exact Finset.mem_union_right _ (Action.names_def μ ▸ Finset.mem_union_right _ h')
        · rcases Finset.mem_union.mp (fn_subset_of_weakStep henv hY₁ h2) with h' | h'
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ h')
          · exact Finset.mem_union_right _ (Action.names_def μ ▸ Finset.mem_union_right _ h')
      obtain ⟨P', Q', π', C', hWc, ⟨W₂, hW₂, hW₂c⟩, hR'⟩ :=
        ih X₁ Y₁ W π₁ C₁ P₁ Q₁ hX₁c hY₁c hR₁ hrest (hrestwf.mono hsub)
      exact ⟨P', Q', π', C', hWc, ⟨W₂, SetRel.mem_weakWordStep_append_iff.mpr
        ⟨Y₁, (SetRel.weakWordStep_singleton (procLTS env) .tau μ).symm ▸ hY₁, hW₂⟩, hW₂c⟩, hR'⟩
  exact hgen ms (C.plug P) (C.plug Q) W 1 C P Q
    (by rw [Proc.perm_one])
    (by rw [Proc.perm_one]) hPQ hpath hwf

/-- Multi-step lifting of a bisimulation up-to static context and contraction starting from a flat
static context. -/
theorem IsPiBisimUpToContextExpansion.step_seq_of_staticCtx [Infinite Name] (henv : env.IsClosed)
    {R : SetRel (Proc Name Const) (Proc Name Const)}
    (hR : IsPiBisimUpToContextExpansion env R)
    {C : StaticCtx Name Const} {P Q W : Proc Name Const} {ms : List (Action Name)}
    (hPQ : (P, Q) ∈ R) (hpath : StepPath env ms (C.plug P) W)
    (hwf : StepSeqWellFormed ms ((C.plug P).fn ∪ (C.plug Q).fn)) :
    ∃ (P' Q' : Proc Name Const) (π : Equiv.Perm Name) (C' : NestedStaticCtx Name Const),
      PiContracts env W (C'.plug (P'.perm π)) ∧
      (∃ W₂, (C.plug Q, W₂) ∈ SetRel.weakWordStep (procLTS env) .tau ms ∧
        PiContracts env W₂ (C'.plug (Q'.perm π))) ∧ (P', Q') ∈ R := by
  simpa [NestedStaticCtx.plug_ofStaticCtx] using
    hR.step_seq henv (C := .ofStaticCtx C) hPQ
      (by simpa [NestedStaticCtx.plug_ofStaticCtx] using hpath)
      (by simpa [NestedStaticCtx.plug_ofStaticCtx] using hwf)

/-- Soundness of bisimulation up-to static context and contraction: every such relation is
contained in fresh-binder weak bisimilarity under a closed environment. -/
theorem IsPiBisimUpToContextExpansion.subset_piWeakBisim [Infinite Name] (henv : env.IsClosed)
    {R : SetRel (Proc Name Const) (Proc Name Const)}
    (hR : IsPiBisimUpToContextExpansion env R) :
    R ⊆ {p | PiWeakBisim env p.1 p.2} := by
  let S : SetRel (Proc Name Const) (Proc Name Const) :=
    {p | ∃ (π : Equiv.Perm Name) (C : NestedStaticCtx Name Const) (P Q : Proc Name Const),
      PiContracts env p.1 (C.plug (P.perm π)) ∧ PiContracts env p.2 (C.plug (Q.perm π)) ∧
      (P, Q) ∈ R}
  have hS : IsPiWeakBisimulation env S := by
    rw [isPiWeakBisimulation_iff]
    refine ⟨⟨by
      rintro X Y ⟨π, C, P, Q, hX, hY, hPQ⟩
      exact ⟨π, C, Q, P, hY, hX,
        ((isPiBisimUpToContextExpansion_iff env R).mp hR).1.symm _ _ hPQ⟩⟩, ?_⟩
    rintro X Y ⟨π, C, P, Q, hX, hY, hPQ⟩ μ X' hs hfrY
    exact upToContextExpansion_closure_step henv hR hX hY hPQ hs hfrY
  rintro ⟨P, Q⟩ hPQ
  exact (piWeakBisim_iff env P Q).mpr ⟨S, hS, 1, .hole, P, Q,
    by rw [NestedStaticCtx.plug_hole, Proc.perm_one],
    by rw [NestedStaticCtx.plug_hole, Proc.perm_one], hPQ⟩

/-- Pointwise soundness of bisimulation up-to static context and contraction. -/
theorem IsPiBisimUpToContextExpansion.piWeakBisim [Infinite Name] (henv : env.IsClosed)
    {R : SetRel (Proc Name Const) (Proc Name Const)}
    (hR : IsPiBisimUpToContextExpansion env R) {P Q : Proc Name Const} (hPQ : (P, Q) ∈ R) :
    PiWeakBisim env P Q :=
  hR.subset_piWeakBisim henv hPQ

end UpToContextExpansion

/-! ### Bisimulation Up-To Weak Bisimilarity -/

section UpToWeakBisim

variable {Name : Type u} {Const : Type v} [DecidableEq Name] {env : ConstEnv Name Const}

/-- Milner's bisimulation up-to weak bisimilarity in the internal π-calculus. -/
def IsPiBisimUpToWeakBisim (env : ConstEnv Name Const)
    (R : SetRel (Proc Name Const) (Proc Name Const)) : Prop :=
  R.IsSymm ∧
    ∀ P Q, (P, Q) ∈ R →
      ∀ μ P', (P, P') ∈ SetRel.strictWeakStep (procLTS env) .tau μ →
        (∀ b ∈ μ.bn, b ∉ P.fn ∪ Q.fn) →
        ∃ Q', (Q, Q') ∈ SetRel.weakStep (procLTS env) .tau μ ∧
          ∃ P₁ Q₁, PiWeakBisim env P' P₁ ∧ (P₁, Q₁) ∈ R ∧ PiWeakBisim env Q₁ Q'

/-- Definitional expansion of `IsPiBisimUpToWeakBisim`. -/
lemma isPiBisimUpToWeakBisim_def (env : ConstEnv Name Const)
    (R : SetRel (Proc Name Const) (Proc Name Const)) :
    IsPiBisimUpToWeakBisim env R =
      (R.IsSymm ∧
        ∀ P Q, (P, Q) ∈ R →
          ∀ μ P', (P, P') ∈ SetRel.strictWeakStep (procLTS env) .tau μ →
            (∀ b ∈ μ.bn, b ∉ P.fn ∪ Q.fn) →
            ∃ Q', (Q, Q') ∈ SetRel.weakStep (procLTS env) .tau μ ∧
              ∃ P₁ Q₁, PiWeakBisim env P' P₁ ∧ (P₁, Q₁) ∈ R ∧ PiWeakBisim env Q₁ Q') := by rfl

/-- Unfolding lemma for `IsPiBisimUpToWeakBisim`. -/
@[simp] theorem isPiBisimUpToWeakBisim_iff (env : ConstEnv Name Const)
    (R : SetRel (Proc Name Const) (Proc Name Const)) :
    IsPiBisimUpToWeakBisim env R ↔
      R.IsSymm ∧
        ∀ P Q, (P, Q) ∈ R →
          ∀ μ P', (P, P') ∈ SetRel.strictWeakStep (procLTS env) .tau μ →
            (∀ b ∈ μ.bn, b ∉ P.fn ∪ Q.fn) →
            ∃ Q', (Q, Q') ∈ SetRel.weakStep (procLTS env) .tau μ ∧
              ∃ P₁ Q₁, PiWeakBisim env P' P₁ ∧ (P₁, Q₁) ∈ R ∧ PiWeakBisim env Q₁ Q' := Iff.rfl

/-- Every fresh-binder weak bisimulation is a bisimulation up-to weak bisimilarity under a closed
environment. -/
theorem IsPiWeakBisimulation.isPiBisimUpToWeakBisim (henv : env.IsClosed)
    {R : SetRel (Proc Name Const) (Proc Name Const)} (hR : IsPiWeakBisimulation env R) :
    IsPiBisimUpToWeakBisim env R := by
  rw [isPiBisimUpToWeakBisim_iff]
  refine ⟨((isPiWeakBisimulation_iff env R).mp hR).1, fun P Q hPQ μ P' hstr hfr => ?_⟩
  obtain ⟨Q', hQ', hR'⟩ :=
    hR.strictWeakStep henv hPQ hstr (fun b hb hm => hfr b hb (Finset.mem_union_right _ hm))
  exact ⟨Q', hQ', P', Q', .refl env P', hR', .refl env Q'⟩

/-- Soundness of bisimulation up-to weak bisimilarity under a closed environment. -/
theorem IsPiBisimUpToWeakBisim.subset_piWeakBisim [Infinite Name] (henv : env.IsClosed)
    {R : SetRel (Proc Name Const) (Proc Name Const)} (hR : IsPiBisimUpToWeakBisim env R) :
    R ⊆ {p | PiWeakBisim env p.1 p.2} := by
  let S : SetRel (Proc Name Const) (Proc Name Const) :=
    {p | ∃ (π : Equiv.Perm Name) (P₁ Q₁ : Proc Name Const),
      PiWeakBisim env p.1 (P₁.perm π) ∧ (P₁, Q₁) ∈ R ∧ PiWeakBisim env (Q₁.perm π) p.2}
  have hS : IsPiWeakBisimulation env S := by
    rw [isPiWeakBisimulation_iff]
    refine ⟨⟨by
      rintro X Y ⟨π, P₁, Q₁, hX, hPQ, hY⟩
      exact ⟨π, Q₁, P₁, hY.symm,
        ((isPiBisimUpToWeakBisim_iff env R).mp hR).1.symm _ _ hPQ, hX.symm⟩⟩, ?_⟩
    rintro X Y ⟨π, P₁, Q₁, hX, hPQ, hY⟩ μ X' hs hfrY
    by_cases hμ : μ = .tau
    · subst hμ
      obtain ⟨P₁', hP₁', hX'w⟩ := piWeakBisim_step hX hs (by simp)
      rcases SetRel.mem_weakStep_iff_strictWeakStep_or_eq_tau.mp hP₁' with hstr | ⟨_, rfl⟩
      · have hstr' : (P₁, P₁'.perm π⁻¹) ∈ SetRel.strictWeakStep (procLTS env) .tau .tau := by
          simpa using strictWeakStep_procLTS_perm henv π⁻¹ hstr
        obtain ⟨Q₁', hQ₁', P₂, Q₂, hP₂, hR₂, hQ₂⟩ :=
          ((isPiBisimUpToWeakBisim_iff env R).mp hR).2 P₁ Q₁ hPQ .tau (P₁'.perm π⁻¹) hstr' (by simp)
        have hQ₁'p : (Q₁.perm π, Q₁'.perm π) ∈ SetRel.weakStep (procLTS env) .tau .tau := by
          simpa using weakStep_procLTS_perm henv π hQ₁'
        have hP₂p : PiWeakBisim env P₁' (P₂.perm π) := by
          have hp := PiWeakBisim.perm henv π hP₂; rwa [Proc.perm_perm_inv] at hp
        obtain ⟨Y', hY', hY'w⟩ := piWeakBisim_weakStep henv hY hQ₁'p (by simp)
        exact ⟨Y', hY', π, P₂, Q₂, hX'w.trans henv hP₂p, hR₂,
          (PiWeakBisim.perm henv π hQ₂).trans henv hY'w⟩
      · exact ⟨Y, SetRel.mem_weakStep_tau_iff.mpr (SetRel.tauStar_refl _ _ Y),
          π, P₁, Q₁, hX'w, hPQ, hY⟩
    · let T : Finset Name := Y.fn ∪ (P₁.perm π).fn ∪ (Q₁.perm π).fn
      obtain ⟨σ, _, hfixY, _, hs', hfresh⟩ := step_fresh_bn_avoid henv hs Y.fn T hfrY
      set μ₁ : Action Name := μ.perm σ
      have hμ₁ : μ₁ ≠ .tau := perm_ne_tau hμ σ
      obtain ⟨P₁', hP₁', hX'w⟩ := piWeakBisim_step hX hs'
        (fun b hb hm => hfresh b hb (by simp only [T, Finset.mem_union]; tauto))
      rw [← SetRel.strictWeakStep_eq_weakStep_of_ne (procLTS env) hμ₁] at hP₁'
      have hstr' :
          (P₁, P₁'.perm π⁻¹) ∈ SetRel.strictWeakStep (procLTS env) .tau (μ₁.perm π⁻¹) := by
        have hp := strictWeakStep_procLTS_perm henv π⁻¹ hP₁'
        rwa [Proc.perm_inv_perm] at hp
      have hfrPQ : ∀ b ∈ (μ₁.perm π⁻¹).bn, b ∉ P₁.fn ∪ Q₁.fn := fun b hb hm => by
        rw [Action.perm_bn, List.mem_map] at hb; rcases hb with ⟨d, hd, rfl⟩
        rcases Finset.mem_union.mp hm with h1' | h2'
        · have hdP := mem_fn_perm_of_inv π h1'
          exact hfresh d hd (by simp only [T, Finset.mem_union]; tauto)
        · have hdQ := mem_fn_perm_of_inv π h2'
          exact hfresh d hd (by simp only [T, Finset.mem_union]; tauto)
      obtain ⟨Q₁', hQ₁', P₂, Q₂, hP₂, hR₂, hQ₂⟩ :=
        ((isPiBisimUpToWeakBisim_iff env R).mp hR).2 P₁ Q₁ hPQ (μ₁.perm π⁻¹) (P₁'.perm π⁻¹)
          hstr' hfrPQ
      have hQ₁'p : (Q₁.perm π, Q₁'.perm π) ∈ SetRel.weakStep (procLTS env) .tau μ₁ := by
        have hp := weakStep_procLTS_perm henv π hQ₁'; rwa [Action.perm_perm_inv] at hp
      have hP₂p : PiWeakBisim env P₁' (P₂.perm π) := by
        have hp := PiWeakBisim.perm henv π hP₂; rwa [Proc.perm_perm_inv] at hp
      obtain ⟨Y', hY', hY'w⟩ := piWeakBisim_weakStep henv hY hQ₁'p
        (fun b hb hm => hfresh b hb (by simp only [T, Finset.mem_union]; tauto))
      have hY'p : (Y.perm σ⁻¹, Y'.perm σ⁻¹) ∈ SetRel.weakStep (procLTS env) .tau μ := by
        have hp := weakStep_procLTS_perm henv σ⁻¹ hY'; rwa [Action.perm_inv_perm] at hp
      have hstepY : (Y, Y'.perm σ⁻¹) ∈ SetRel.weakStep (procLTS env) .tau μ :=
        weakStep_of_equivAlpha_of_ne hμ (Proc.EquivAlpha.perm_of_eqOn_fn (eqOn_inv hfixY)).symm hY'p
      have hX'fin : PiWeakBisim env X' (P₂.perm (σ⁻¹ * π)) := by
        have hp := PiWeakBisim.perm henv σ⁻¹ (hX'w.trans henv hP₂p)
        rwa [Proc.perm_inv_perm, Proc.perm_mul] at hp
      have hY'fin : PiWeakBisim env (Q₂.perm (σ⁻¹ * π)) (Y'.perm σ⁻¹) := by
        have hp := PiWeakBisim.perm henv σ⁻¹ ((PiWeakBisim.perm henv π hQ₂).trans henv hY'w)
        rwa [Proc.perm_mul] at hp
      exact ⟨Y'.perm σ⁻¹, hstepY, σ⁻¹ * π, P₂, Q₂, hX'fin, hR₂, hY'fin⟩
  rintro ⟨P, Q⟩ hPQ
  exact (piWeakBisim_iff env P Q).mpr ⟨S, hS, 1, P, Q,
    by rw [Proc.perm_one], hPQ,
    by rw [Proc.perm_one]⟩

/-- Pointwise soundness of bisimulation up-to weak bisimilarity. -/
theorem IsPiBisimUpToWeakBisim.piWeakBisim [Infinite Name] (henv : env.IsClosed)
    {R : SetRel (Proc Name Const) (Proc Name Const)} (hR : IsPiBisimUpToWeakBisim env R)
    {P Q : Proc Name Const} (hPQ : (P, Q) ∈ R) : PiWeakBisim env P Q :=
  hR.subset_piWeakBisim henv hPQ

end UpToWeakBisim

end InternalPi

end
