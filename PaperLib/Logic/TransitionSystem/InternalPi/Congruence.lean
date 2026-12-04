module

public import PaperLib.Logic.TransitionSystem.InternalPi.LTS
public import PaperLib.Logic.TransitionSystem.InternalPi.StaticContext
import Mathlib.Data.Finset.Insert

/-!
# Polyadic Internal π-Calculus: Preorder, Equivalence, and Precongruence

This module develops the behavioural preorder, equivalence, inclusion hierarchy, and static-context
precongruence theory for the polyadic internal π-calculus (πI) over the Barendregt fresh-binder
behavioural relations from `PaperLib.Logic.TransitionSystem.InternalPi.LTS`:

- **Preorder, equivalence, and inclusion hierarchy**: reflexivity, symmetry, transitivity, and
  inclusions `PiStrongBisim → PiExpands → PiWeakBisim → PiTraceEquiv`, `PiDivWeakBisim →
  PiWeakBisim`, and `PiContracts` duality, together with weak-transition lifting lemmas for
  `IsPiWeakBisimulation` and `IsPiExpansion`.
- **Precongruence under static constructors**: precongruence under parallel composition (`par`),
  name restriction (`res`, `resList`), and static contexts (`StaticCtx.plug`) for all four
  relations `PiStrongBisim`, `PiExpands`, `PiContracts`, and `PiWeakBisim`.

## Formalization Notes

None.

All results are proved under standard Lean axioms.
-/

public section

namespace InternalPi

universe u v

/-! ### Private Freshness, Lifting, and Up-To Helpers -/

section Helpers

variable {Name : Type u} {Const : Type v} [DecidableEq Name] {env : ConstEnv Name Const}

private theorem size_resList {Name : Type u} {Const : Type v}
    (cs : List Name) (P : Proc Name Const) :
    (Proc.resList cs P).size = P.size + cs.length := by
  induction cs with
  | nil => rw [Proc.resList_nil, List.length_nil, Nat.add_zero]
  | cons c cs ih => rw [Proc.resList_cons, Proc.size_res, ih, List.length_cons, Nat.add_assoc]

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

private theorem tauStar_resList {cs : List Name} {P Q : Proc Name Const}
    (h : (P, Q) ∈ SetRel.tauStar (procLTS env) .tau) :
    (Proc.resList cs P, Proc.resList cs Q) ∈ SetRel.tauStar (procLTS env) .tau := by
  rw [SetRel.mem_tauStar_iff] at h ⊢
  induction h with
  | refl => exact .refl
  | tail _ hs ih =>
    exact ih.tail ((mem_procLTS_iff ..).mpr (Step.resList ((mem_procLTS_iff ..).mp hs) (by simp)))

private theorem tauStar_parL {P P' Q : Proc Name Const}
    (h : (P, P') ∈ SetRel.tauStar (procLTS env) .tau) :
    (Proc.par P Q, Proc.par P' Q) ∈ SetRel.tauStar (procLTS env) .tau := by
  rw [SetRel.mem_tauStar_iff] at h ⊢
  induction h with
  | refl => exact .refl
  | tail _ hs ih =>
    exact ih.tail ((mem_procLTS_iff ..).mpr (Step.parL ((mem_procLTS_iff ..).mp hs) (by simp)))

private theorem tauStar_parR {P Q Q' : Proc Name Const}
    (h : (Q, Q') ∈ SetRel.tauStar (procLTS env) .tau) :
    (Proc.par P Q, Proc.par P Q') ∈ SetRel.tauStar (procLTS env) .tau := by
  rw [SetRel.mem_tauStar_iff] at h ⊢
  induction h with
  | refl => exact .refl
  | tail _ hs ih =>
    exact ih.tail ((mem_procLTS_iff ..).mpr (Step.parR ((mem_procLTS_iff ..).mp hs) (by simp)))

private theorem strictWeakStep_resList {μ : Action Name} {cs : List Name} {P Q : Proc Name Const}
    (h : (P, Q) ∈ SetRel.strictWeakStep (procLTS env) .tau μ) (hcs : ∀ c ∈ cs, c ∉ μ.names) :
    (Proc.resList cs P, Proc.resList cs Q) ∈ SetRel.strictWeakStep (procLTS env) .tau μ := by
  rcases SetRel.mem_strictWeakStep_iff.mp h with ⟨P₁, P₂, h1, h2, h3⟩
  exact SetRel.mem_strictWeakStep_iff.mpr
    ⟨_, _, tauStar_resList h1,
      (mem_procLTS_iff ..).mpr (Step.resList ((mem_procLTS_iff ..).mp h2) hcs),
      tauStar_resList h3⟩

private theorem weakStep_resList {μ : Action Name} {cs : List Name} {P Q : Proc Name Const}
    (h : (P, Q) ∈ SetRel.weakStep (procLTS env) .tau μ) (hcs : ∀ c ∈ cs, c ∉ μ.names) :
    (Proc.resList cs P, Proc.resList cs Q) ∈ SetRel.weakStep (procLTS env) .tau μ := by
  rcases SetRel.mem_weakStep_iff.mp h with ⟨P₁, P₂, h1, h2, h3⟩
  refine SetRel.mem_weakStep_iff.mpr ⟨_, _, tauStar_resList h1, ?_, tauStar_resList h3⟩
  rcases SetRel.mem_optStep_iff.mp h2 with hs | ⟨rfl, rfl⟩
  · exact SetRel.mem_optStep_of_step Action.tau
      ((mem_procLTS_iff ..).mpr (Step.resList ((mem_procLTS_iff ..).mp hs) hcs))
  · exact SetRel.mem_optStep_tau_refl (procLTS env) .tau _

private theorem strictWeakStep_parL {μ : Action Name} {P P' Q : Proc Name Const}
    (h : (P, P') ∈ SetRel.strictWeakStep (procLTS env) .tau μ) (hfr : ∀ b ∈ μ.bn, b ∉ Q.fn) :
    (Proc.par P Q, Proc.par P' Q) ∈ SetRel.strictWeakStep (procLTS env) .tau μ := by
  rcases SetRel.mem_strictWeakStep_iff.mp h with ⟨P₁, P₂, h1, h2, h3⟩
  exact SetRel.mem_strictWeakStep_iff.mpr
    ⟨_, _, tauStar_parL h1, (mem_procLTS_iff ..).mpr (Step.parL ((mem_procLTS_iff ..).mp h2) hfr),
      tauStar_parL h3⟩

private theorem strictWeakStep_parR {μ : Action Name} {P Q Q' : Proc Name Const}
    (h : (Q, Q') ∈ SetRel.strictWeakStep (procLTS env) .tau μ) (hfr : ∀ b ∈ μ.bn, b ∉ P.fn) :
    (Proc.par P Q, Proc.par P Q') ∈ SetRel.strictWeakStep (procLTS env) .tau μ := by
  rcases SetRel.mem_strictWeakStep_iff.mp h with ⟨Q₁, Q₂, h1, h2, h3⟩
  exact SetRel.mem_strictWeakStep_iff.mpr
    ⟨_, _, tauStar_parR h1, (mem_procLTS_iff ..).mpr (Step.parR ((mem_procLTS_iff ..).mp h2) hfr),
      tauStar_parR h3⟩

private theorem weakStep_parL {μ : Action Name} {P P' Q : Proc Name Const}
    (h : (P, P') ∈ SetRel.weakStep (procLTS env) .tau μ) (hfr : ∀ b ∈ μ.bn, b ∉ Q.fn) :
    (Proc.par P Q, Proc.par P' Q) ∈ SetRel.weakStep (procLTS env) .tau μ := by
  rcases SetRel.mem_weakStep_iff.mp h with ⟨P₁, P₂, h1, h2, h3⟩
  refine SetRel.mem_weakStep_iff.mpr ⟨_, _, tauStar_parL h1, ?_, tauStar_parL h3⟩
  rcases SetRel.mem_optStep_iff.mp h2 with hs | ⟨rfl, rfl⟩
  · exact SetRel.mem_optStep_of_step Action.tau
      ((mem_procLTS_iff ..).mpr (Step.parL ((mem_procLTS_iff ..).mp hs) hfr))
  · exact SetRel.mem_optStep_tau_refl (procLTS env) .tau _

private theorem weakStep_parR {μ : Action Name} {P Q Q' : Proc Name Const}
    (h : (Q, Q') ∈ SetRel.weakStep (procLTS env) .tau μ) (hfr : ∀ b ∈ μ.bn, b ∉ P.fn) :
    (Proc.par P Q, Proc.par P Q') ∈ SetRel.weakStep (procLTS env) .tau μ := by
  rcases SetRel.mem_weakStep_iff.mp h with ⟨Q₁, Q₂, h1, h2, h3⟩
  refine SetRel.mem_weakStep_iff.mpr ⟨_, _, tauStar_parR h1, ?_, tauStar_parR h3⟩
  rcases SetRel.mem_optStep_iff.mp h2 with hs | ⟨rfl, rfl⟩
  · exact SetRel.mem_optStep_of_step Action.tau
      ((mem_procLTS_iff ..).mpr (Step.parR ((mem_procLTS_iff ..).mp hs) hfr))
  · exact SetRel.mem_optStep_tau_refl (procLTS env) .tau _

private theorem strictWeakStep_com {ν : Action Name} {P P' Q Q' : Proc Name Const}
    (hP : (P, P') ∈ SetRel.strictWeakStep (procLTS env) .tau ν)
    (hQ : (Q, Q') ∈ SetRel.strictWeakStep (procLTS env) .tau ν.comp) (hio : ν.isIO) :
    (Proc.par P Q, Proc.resList ν.bn (Proc.par P' Q')) ∈
      SetRel.strictWeakStep (procLTS env) .tau .tau := by
  rcases SetRel.mem_strictWeakStep_iff.mp hP with ⟨P₁, P₂, hP1, hP2, hP3⟩
  rcases SetRel.mem_strictWeakStep_iff.mp hQ with ⟨Q₁, Q₂, hQ1, hQ2, hQ3⟩
  have hpre : (Proc.par P Q, Proc.par P₁ Q₁) ∈ SetRel.tauStar (procLTS env) .tau :=
    SetRel.tauStar_trans (tauStar_parL hP1) (tauStar_parR hQ1)
  have hmid : (Proc.par P₁ Q₁, Proc.resList ν.bn (Proc.par P₂ Q₂)) ∈ procLTS env .tau :=
    (mem_procLTS_iff ..).mpr
      (Step.com ((mem_procLTS_iff ..).mp hP2) ((mem_procLTS_iff ..).mp hQ2) hio)
  have hpost : (Proc.resList ν.bn (Proc.par P₂ Q₂), Proc.resList ν.bn (Proc.par P' Q')) ∈
      SetRel.tauStar (procLTS env) .tau :=
    tauStar_resList (SetRel.tauStar_trans (tauStar_parL hP3) (tauStar_parR hQ3))
  exact SetRel.mem_strictWeakStep_iff.mpr ⟨_, _, hpre, hmid, hpost⟩

private theorem exists_resList_fresh_pair [Infinite Name]
    (cs : List Name) (A B : Proc Name Const) (S : Finset Name) :
    ∃ (cs' : List Name) (π : Equiv.Perm Name),
      (∀ c ∈ cs', c ∉ S) ∧
      (Proc.resList cs A).EquivAlpha (Proc.resList cs' (A.perm π)) ∧
      (Proc.resList cs B).EquivAlpha (Proc.resList cs' (B.perm π)) := by
  induction cs with
  | nil => exact ⟨[], 1, by simp, by simp [Proc.EquivAlpha.refl], by simp [Proc.EquivAlpha.refl]⟩
  | cons c cs ih =>
    obtain ⟨cs', π₁, hcs', hA, hB⟩ := ih
    let F : Finset Name := S ∪ (Proc.resList cs' (A.perm π₁)).fn ∪
      (Proc.resList cs' (B.perm π₁)).fn ∪ cs'.toFinset
    obtain ⟨c', hc'⟩ := Infinite.exists_notMem_finset F
    have hc'S : c' ∉ S := fun h => hc' (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
    have hc'A : c' ∉ (Proc.resList cs' (A.perm π₁)).fn := fun h => hc' (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
    have hc'B : c' ∉ (Proc.resList cs' (B.perm π₁)).fn := fun h => hc' (Finset.mem_union_left _
      (Finset.mem_union_right _ h))
    have hc'cs : c' ∉ cs' := fun h => hc' (Finset.mem_union_right _ (List.mem_toFinset.mpr h))
    let σ : Equiv.Perm Name := Equiv.swap c c'
    refine ⟨c' :: cs'.map σ, σ * π₁, ?_, ?_, ?_⟩
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hx
      · exact hc'S
      · rcases List.mem_map.mp hx with ⟨d, hd, rfl⟩
        by_cases hdc : d = c
        · subst hdc; simpa [σ] using hc'S
        · have hdc' : d ≠ c' := fun h => hc'cs (h ▸ hd)
          simpa [σ, Equiv.swap_apply_of_ne_of_ne hdc hdc'] using hcs' d hd
    · rw [Proc.resList_cons, Proc.resList_cons]
      have h1 : (Proc.res c (Proc.resList cs A)).EquivAlpha
          (Proc.res c (Proc.resList cs' (A.perm π₁))) :=
        .res 1 rfl (fun _ _ => rfl) (by simpa using hA)
      have h2 := @Proc.EquivAlpha.res_swap_fresh _ _ _ c c' (Proc.resList cs' (A.perm π₁)) hc'A
      simpa [σ, Proc.perm_resList, Proc.perm_mul] using h1.trans h2
    · rw [Proc.resList_cons, Proc.resList_cons]
      have h1 : (Proc.res c (Proc.resList cs B)).EquivAlpha
          (Proc.res c (Proc.resList cs' (B.perm π₁))) :=
        .res 1 rfl (fun _ _ => rfl) (by simpa using hB)
      have h2 := @Proc.EquivAlpha.res_swap_fresh _ _ _ c c' (Proc.resList cs' (B.perm π₁)) hc'B
      simpa [σ, Proc.perm_resList, Proc.perm_mul] using h1.trans h2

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

private theorem resList_par_step_inv [Infinite Name] (henv : env.IsClosed)
    {cs : List Name} {A B P₁ P₂ Q₁ Q₂ A' : Proc Name Const} {μ : Action Name}
    (hA : A.EquivAlpha (Proc.resList cs (.par P₁ Q₁)))
    (hB : B.EquivAlpha (Proc.resList cs (.par P₂ Q₂)))
    (hs : Step env μ A A') (hfr : ∀ b ∈ μ.bn, b ∉ B.fn) :
    ∃ (cs' : List Name) (π : Equiv.Perm Name) (W : Proc Name Const),
      (∀ c ∈ cs', c ∉ μ.names) ∧
      B.EquivAlpha (Proc.resList cs' (.par (P₂.perm π) (Q₂.perm π))) ∧
      (∀ b ∈ μ.bn, b ∉ (P₂.perm π).fn ∧ b ∉ (Q₂.perm π).fn) ∧
      Step env μ (.par (P₁.perm π) (Q₁.perm π)) W ∧
      A'.EquivAlpha (Proc.resList cs' W) := by
  obtain ⟨cs', π, hcs', hα1, hα2⟩ :=
    exists_resList_fresh_pair cs (.par P₁ Q₁) (.par P₂ Q₂) μ.names
  have hA' : A.EquivAlpha (Proc.resList cs' (.par (P₁.perm π) (Q₁.perm π))) := by
    simpa [Proc.perm_par] using hA.trans hα1
  have hB' : B.EquivAlpha (Proc.resList cs' (.par (P₂.perm π) (Q₂.perm π))) := by
    simpa [Proc.perm_par] using hB.trans hα2
  have hfr2 : ∀ b ∈ μ.bn, b ∉ (P₂.perm π).fn ∧ b ∉ (Q₂.perm π).fn := by
    intro b hb
    have hnot : b ∉ (Proc.resList cs' (.par (P₂.perm π) (Q₂.perm π))).fn :=
      hB'.fn_eq ▸ hfr b hb
    have hbcs : b ∉ cs' := fun h => hcs' b h (Action.names_def μ ▸ Finset.mem_union_right _
      (List.mem_toFinset.mpr hb))
    simp only [Proc.fn_resList, Proc.fn_par, Finset.mem_sdiff, Finset.mem_union,
      List.mem_toFinset, not_and] at hnot
    exact ⟨fun h => (hnot (Or.inl h)) hbcs, fun h => (hnot (Or.inr h)) hbcs⟩
  obtain ⟨W, hW, hA'W⟩ := Step.resList_inv_of_notMem henv (Step.alpha hA'.symm hs) hcs'
  exact ⟨cs', π, W, hcs', hB', hfr2, hW, hA'W⟩

private theorem res_step_inv [Infinite Name] (henv : env.IsClosed)
    {y : Name} {A B P₁ Q₁ A' : Proc Name Const} {μ : Action Name}
    (hA : A.EquivAlpha (.res y P₁)) (hB : B.EquivAlpha (.res y Q₁))
    (hs : Step env μ A A') (hfr : ∀ b ∈ μ.bn, b ∉ B.fn) :
    ∃ (z : Name) (π : Equiv.Perm Name) (P' : Proc Name Const),
      z ∉ μ.names ∧
      B.EquivAlpha (.res z (Q₁.perm π)) ∧
      (∀ b ∈ μ.bn, b ∉ (Q₁.perm π).fn) ∧
      Step env μ (P₁.perm π) P' ∧
      A'.EquivAlpha (.res z P') := by
  obtain ⟨cs', π, hcs', hα1, hα2⟩ := exists_resList_fresh_pair [y] P₁ Q₁ μ.names
  have hA' : A.EquivAlpha (Proc.resList cs' (P₁.perm π)) :=
    hA.trans ((by rw [Proc.resList_cons, Proc.resList_nil] :
      Proc.res y P₁ = Proc.resList [y] P₁) ▸ hα1)
  have hB' : B.EquivAlpha (Proc.resList cs' (Q₁.perm π)) :=
    hB.trans ((by rw [Proc.resList_cons, Proc.resList_nil] :
      Proc.res y Q₁ = Proc.resList [y] Q₁) ▸ hα2)
  have hfr2 : ∀ b ∈ μ.bn, b ∉ (Q₁.perm π).fn := by
    intro b hb hm
    have hnot : b ∉ (Proc.resList cs' (Q₁.perm π)).fn := hB'.fn_eq ▸ hfr b hb
    have hbcs : b ∉ cs' := fun h => hcs' b h (Action.names_def μ ▸ Finset.mem_union_right _
      (List.mem_toFinset.mpr hb))
    rw [Proc.fn_resList, Finset.mem_sdiff, List.mem_toFinset] at hnot
    exact hnot ⟨hm, hbcs⟩
  obtain ⟨P', hP', hA'P'⟩ := Step.resList_inv_of_notMem henv (Step.alpha hA'.symm hs) hcs'
  cases cs' with
  | nil =>
    have hsz := hα1.size_eq
    rw [size_resList, size_resList, Proc.size_perm] at hsz
    simp at hsz
  | cons z zs =>
    cases zs with
    | nil =>
      rw [Proc.resList_cons, Proc.resList_nil] at hB' hA'P'
      exact ⟨z, π, P', hcs' z (List.mem_cons_self ..), hB', hfr2, hP', hA'P'⟩
    | cons _ _ =>
      have hsz := hα1.size_eq
      rw [size_resList, size_resList, Proc.size_perm] at hsz
      simp at hsz

end Helpers

/-! ### Preorder, Equivalence, Lifting, and Inclusion Hierarchy -/

section PreorderAndInclusions

variable {Name : Type u} {Const : Type v} [DecidableEq Name] {env : ConstEnv Name Const}

/-- Lifting `tauStar` along a fresh-binder weak bisimulation. -/
theorem IsPiWeakBisimulation.tauStar {R : SetRel (Proc Name Const) (Proc Name Const)}
    (hR : IsPiWeakBisimulation env R) {P Q P' : Proc Name Const} (hPQ : (P, Q) ∈ R)
    (h : (P, P') ∈ SetRel.tauStar (procLTS env) .tau) :
    ∃ Q', (Q, Q') ∈ SetRel.tauStar (procLTS env) .tau ∧ (P', Q') ∈ R := by
  rw [SetRel.mem_tauStar_iff] at h
  induction h using Relation.ReflTransGen.head_induction_on generalizing Q with
  | refl => exact ⟨Q, SetRel.tauStar_refl _ _ Q, hPQ⟩
  | head hs _ ih =>
    obtain ⟨Q₁, hQ₁, hR₁⟩ := hR.step hPQ ((mem_procLTS_iff ..).mp hs) (by simp)
    obtain ⟨Q', hQ', hR'⟩ := ih hR₁
    exact ⟨Q', SetRel.tauStar_trans (SetRel.mem_weakStep_tau_iff.mp hQ₁) hQ', hR'⟩

/-- Lifting `weakStep` along a fresh-binder weak bisimulation under a closed environment. -/
theorem IsPiWeakBisimulation.weakStep (henv : env.IsClosed)
    {R : SetRel (Proc Name Const) (Proc Name Const)} (hR : IsPiWeakBisimulation env R)
    {P Q P' : Proc Name Const} {μ : Action Name} (hPQ : (P, Q) ∈ R)
    (h : (P, P') ∈ SetRel.weakStep (procLTS env) .tau μ) (hfr : ∀ b ∈ μ.bn, b ∉ Q.fn) :
    ∃ Q', (Q, Q') ∈ SetRel.weakStep (procLTS env) .tau μ ∧ (P', Q') ∈ R := by
  rcases SetRel.mem_weakStep_iff.mp h with ⟨P₁, P₂, h1, h2, h3⟩
  obtain ⟨Q₁, hQ₁, hR₁⟩ := hR.tauStar hPQ h1
  have hfr₁ : ∀ b ∈ μ.bn, b ∉ Q₁.fn := fun b hb hm => hfr b hb (fn_subset_of_tauStar henv hQ₁ hm)
  obtain ⟨Q₂, hQ₂, hR₂⟩ : ∃ Q₂, (Q₁, Q₂) ∈ SetRel.weakStep (procLTS env) .tau μ ∧ (P₂, Q₂) ∈ R := by
    rcases SetRel.mem_optStep_iff.mp h2 with hs | ⟨rfl, rfl⟩
    · exact hR.step hR₁ ((mem_procLTS_iff ..).mp hs) hfr₁
    · exact ⟨Q₁, SetRel.mem_weakStep_tau_iff.mpr (SetRel.tauStar_refl _ _ Q₁), hR₁⟩
  obtain ⟨Q', hQ', hR'⟩ := hR.tauStar hR₂ h3
  rcases SetRel.mem_weakStep_iff.mp hQ₂ with ⟨M₁, M₂, hm1, hm2, hm3⟩
  exact ⟨Q', SetRel.mem_weakStep_iff.mpr
    ⟨M₁, M₂, SetRel.tauStar_trans hQ₁ hm1, hm2, SetRel.tauStar_trans hm3 hQ'⟩, hR'⟩

/-- Lifting `strictWeakStep` along a fresh-binder weak bisimulation under a closed environment. -/
theorem IsPiWeakBisimulation.strictWeakStep (henv : env.IsClosed)
    {R : SetRel (Proc Name Const) (Proc Name Const)} (hR : IsPiWeakBisimulation env R)
    {P Q P' : Proc Name Const} {μ : Action Name} (hPQ : (P, Q) ∈ R)
    (h : (P, P') ∈ SetRel.strictWeakStep (procLTS env) .tau μ) (hfr : ∀ b ∈ μ.bn, b ∉ Q.fn) :
    ∃ Q', (Q, Q') ∈ SetRel.weakStep (procLTS env) .tau μ ∧ (P', Q') ∈ R :=
  hR.weakStep henv hPQ (SetRel.strictWeakStep_subset_weakStep _ _ _ h) hfr

/-- Lifting `weakWordStep` along a fresh-binder weak bisimulation for well-formed traces. -/
theorem IsPiWeakBisimulation.weakWordStep (henv : env.IsClosed)
    {R : SetRel (Proc Name Const) (Proc Name Const)} (hR : IsPiWeakBisimulation env R)
    {s : Trace Name} {P Q P' : Proc Name Const} (hPQ : (P, Q) ∈ R)
    (hwf : Trace.IsWellFormed s (P.fn ∪ Q.fn))
    (h : (P, P') ∈ SetRel.weakWordStep (procLTS env) .tau s) :
    ∃ Q', (Q, Q') ∈ SetRel.weakWordStep (procLTS env) .tau s ∧ (P', Q') ∈ R := by
  induction s generalizing P Q with
  | nil =>
    rw [SetRel.weakWordStep_nil] at h ⊢
    exact hR.tauStar hPQ h
  | cons μ s ih =>
    rcases (Trace.isWellFormed_cons μ s _).mp hwf with ⟨_, hμwf, hswf⟩
    have h1 : (P, P') ∈ SetRel.weakWordStep (procLTS env) .tau ([μ] ++ s) := h
    rw [SetRel.mem_weakWordStep_append_iff, SetRel.weakWordStep_singleton] at h1
    rcases h1 with ⟨P₁, hP₁, hrest⟩
    have hfr : ∀ b ∈ μ.bn, b ∉ Q.fn := fun b hb hm =>
      (((Action.isWellFormed_iff μ _).mp hμwf).2 b hb).2 (Finset.mem_union_right _ hm)
    obtain ⟨Q₁, hQ₁, hR₁⟩ := hR.weakStep henv hPQ hP₁ hfr
    have hsub : P₁.fn ∪ Q₁.fn ⊆ P.fn ∪ Q.fn ∪ μ.names := by
      intro x hx
      rw [Finset.mem_union] at hx
      rcases hx with h1 | h2
      · rcases Finset.mem_union.mp (fn_subset_of_weakStep henv hP₁ h1) with h' | h'
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ h')
        · exact Finset.mem_union_right _ (Action.names_def μ ▸ Finset.mem_union_right _ h')
      · rcases Finset.mem_union.mp (fn_subset_of_weakStep henv hQ₁ h2) with h' | h'
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ h')
        · exact Finset.mem_union_right _ (Action.names_def μ ▸ Finset.mem_union_right _ h')
    obtain ⟨Q', hQ', hR'⟩ := ih hR₁ (hswf.mono hsub) hrest
    have hres : (Q, Q') ∈ SetRel.weakWordStep (procLTS env) .tau ([μ] ++ s) :=
      SetRel.mem_weakWordStep_append_iff.mpr
        ⟨Q₁, (SetRel.weakWordStep_singleton (procLTS env) .tau μ).symm ▸ hQ₁, hQ'⟩
    exact ⟨Q', hres, hR'⟩

/-- Lifting `tauStar` from the left of a fresh-binder expansion. -/
theorem IsPiExpansion.tauStar_left {R : SetRel (Proc Name Const) (Proc Name Const)}
    (hR : IsPiExpansion env R) {P Q P' : Proc Name Const} (hPQ : (P, Q) ∈ R)
    (h : (P, P') ∈ SetRel.tauStar (procLTS env) .tau) :
    ∃ Q', (Q, Q') ∈ SetRel.tauStar (procLTS env) .tau ∧ (P', Q') ∈ R := by
  rw [SetRel.mem_tauStar_iff] at h
  induction h using Relation.ReflTransGen.head_induction_on generalizing Q with
  | refl => exact ⟨Q, SetRel.tauStar_refl _ _ Q, hPQ⟩
  | head hs _ ih =>
    obtain ⟨Q₁, hQ₁, hR₁⟩ := hR.step_left hPQ ((mem_procLTS_iff ..).mp hs) (by simp)
    obtain ⟨Q', hQ', hR'⟩ := ih hR₁
    exact ⟨Q', SetRel.tauStar_trans (SetRel.mem_strictWeakStep_tau_imp_tauStar hQ₁) hQ', hR'⟩

/-- Lifting `strictWeakStep` from the left of a fresh-binder expansion. -/
theorem IsPiExpansion.strictWeakStep_left (henv : env.IsClosed)
    {R : SetRel (Proc Name Const) (Proc Name Const)} (hR : IsPiExpansion env R)
    {P Q P' : Proc Name Const} {μ : Action Name} (hPQ : (P, Q) ∈ R)
    (h : (P, P') ∈ SetRel.strictWeakStep (procLTS env) .tau μ) (hfr : ∀ b ∈ μ.bn, b ∉ Q.fn) :
    ∃ Q', (Q, Q') ∈ SetRel.strictWeakStep (procLTS env) .tau μ ∧ (P', Q') ∈ R := by
  rcases SetRel.mem_strictWeakStep_iff.mp h with ⟨P₁, P₂, h1, h2, h3⟩
  obtain ⟨Q₁, hQ₁, hR₁⟩ := hR.tauStar_left hPQ h1
  have hfr₁ : ∀ b ∈ μ.bn, b ∉ Q₁.fn := fun b hb hm => hfr b hb (fn_subset_of_tauStar henv hQ₁ hm)
  obtain ⟨Q₂, hQ₂, hR₂⟩ := hR.step_left hR₁ ((mem_procLTS_iff ..).mp h2) hfr₁
  obtain ⟨Q', hQ', hR'⟩ := hR.tauStar_left hR₂ h3
  exact ⟨Q', SetRel.tauStar_strictWeakStep_tauStar hQ₁ hQ₂ hQ', hR'⟩

/-- Lifting `optStep` from the right of a fresh-binder expansion. -/
theorem IsPiExpansion.optStep_right {R : SetRel (Proc Name Const) (Proc Name Const)}
    (hR : IsPiExpansion env R) {P Q Q' : Proc Name Const} {μ : Action Name} (hPQ : (P, Q) ∈ R)
    (h : (Q, Q') ∈ SetRel.optStep (procLTS env) .tau μ) (hfr : ∀ b ∈ μ.bn, b ∉ P.fn) :
    ∃ P', (P, P') ∈ SetRel.optStep (procLTS env) .tau μ ∧ (P', Q') ∈ R := by
  rcases SetRel.mem_optStep_iff.mp h with hs | ⟨rfl, rfl⟩
  · exact hR.step_right hPQ ((mem_procLTS_iff ..).mp hs) hfr
  · exact ⟨P, SetRel.mem_optStep_tau_refl _ _ P, hPQ⟩

/-- Reflexivity of `PiStrongBisim`. -/
@[refl] theorem PiStrongBisim.refl (env : ConstEnv Name Const) (P : Proc Name Const) :
    PiStrongBisim env P P := (Proc.EquivAlpha.refl P).piStrongBisim env

/-- Symmetry of `PiStrongBisim`. -/
@[symm] theorem PiStrongBisim.symm {P Q : Proc Name Const} (h : PiStrongBisim env P Q) :
    PiStrongBisim env Q P := by
  rcases (piStrongBisim_iff env P Q).mp h with ⟨R, hR, hPQ⟩
  exact (piStrongBisim_iff env Q P).mpr ⟨R, hR, hR.symm hPQ⟩

/-- Transitivity of `PiStrongBisim`. -/
theorem PiStrongBisim.trans [Infinite Name] (henv : env.IsClosed) {P Q S : Proc Name Const}
    (hPQ : PiStrongBisim env P Q) (hQS : PiStrongBisim env Q S) : PiStrongBisim env P S := by
  let R : SetRel (Proc Name Const) (Proc Name Const) :=
    {p | ∃ M, PiStrongBisim env p.1 M ∧ PiStrongBisim env M p.2}
  refine (piStrongBisim_iff env P S).mpr ⟨R, (isPiStrongBisimulation_iff ..).mpr
    ⟨⟨by rintro A B ⟨M, h1, h2⟩; exact ⟨M, h2.symm, h1.symm⟩⟩, ?_⟩, ⟨Q, hPQ, hQS⟩⟩
  rintro A C ⟨M, hAM, hMC⟩ μ A' hs hfr
  obtain ⟨π, _, hfixC, hfixμ, hs', hfresh⟩ := step_fresh_bn_avoid henv hs C.fn (M.fn ∪ C.fn) hfr
  have hfrM : ∀ b ∈ (μ.perm π).bn, b ∉ M.fn :=
    fun b hb hm => hfresh b hb (Finset.mem_union_left _ hm)
  have hfrC : ∀ b ∈ (μ.perm π).bn, b ∉ C.fn :=
    fun b hb hm => hfresh b hb (Finset.mem_union_right _ hm)
  rcases (piStrongBisim_iff env A M).mp hAM with ⟨R₁, hR₁, h1⟩
  obtain ⟨M', hM', hr₁⟩ := hR₁.step h1 hs' hfrM
  rcases (piStrongBisim_iff env M C).mp hMC with ⟨R₂, hR₂, h2⟩
  obtain ⟨C', hC', hr₂⟩ := hR₂.step h2 hM' hfrC
  have hfixC' : ∀ x ∈ C.fn, π⁻¹ x = x := fun x hx =>
    Equiv.Perm.inv_eq_iff_eq.mpr (hfixC x hx).symm
  have hstepC : Step env μ C (C'.perm π⁻¹) :=
    Step.alpha (Proc.EquivAlpha.perm_of_eqOn_fn hfixC').symm
      (by simpa using hC'.perm henv π⁻¹)
  exact ⟨C'.perm π⁻¹, hstepC, M'.perm π⁻¹,
    by simpa using (PiStrongBisim.perm henv π⁻¹ ((piStrongBisim_iff ..).mpr ⟨R₁, hR₁, hr₁⟩)),
    PiStrongBisim.perm henv π⁻¹ ((piStrongBisim_iff ..).mpr ⟨R₂, hR₂, hr₂⟩)⟩

/-- Every fresh-binder strong bisimulation is a fresh-binder expansion. -/
theorem IsPiStrongBisimulation.isPiExpansion {R : SetRel (Proc Name Const) (Proc Name Const)}
    (hR : IsPiStrongBisimulation env R) : IsPiExpansion env R := by
  rw [isPiExpansion_iff]
  intro _ _ hPQ
  exact ⟨fun _ _ hs hfr => by
      obtain ⟨Q', hQ', hr⟩ := hR.step hPQ hs hfr
      exact ⟨Q', SetRel.mem_strictWeakStep_of_step Action.tau ((mem_procLTS_iff ..).mpr hQ'), hr⟩,
    fun _ _ hs hfr => by
      obtain ⟨P', hP', hr⟩ := hR.step (hR.symm hPQ) hs hfr
      exact ⟨P', SetRel.mem_optStep_of_step Action.tau ((mem_procLTS_iff ..).mpr hP'), hR.symm hr⟩⟩

/-- Strong bisimilarity implies expansion. -/
theorem PiStrongBisim.piExpands {P Q : Proc Name Const} (h : PiStrongBisim env P Q) :
    PiExpands env P Q := by
  rcases (piStrongBisim_iff env P Q).mp h with ⟨R, hR, hPQ⟩
  exact (piExpands_iff env P Q).mpr ⟨R, hR.isPiExpansion, hPQ⟩

/-- Strong bisimilarity implies contraction. -/
theorem PiStrongBisim.piContracts {P Q : Proc Name Const} (h : PiStrongBisim env P Q) :
    PiContracts env P Q := (piContracts_iff env P Q).mpr h.symm.piExpands

/-- Symmetrization of a fresh-binder expansion is a fresh-binder weak bisimulation. -/
theorem IsPiExpansion.isPiWeakBisimulation_union_inv
    {R : SetRel (Proc Name Const) (Proc Name Const)} (hR : IsPiExpansion env R) :
    IsPiWeakBisimulation env (R ∪ R.inv) := by
  rw [isPiWeakBisimulation_iff]
  refine ⟨⟨by rintro _ _ (h | h); exacts [Or.inr h, Or.inl h]⟩, ?_⟩
  rintro U V (h | h) μ U' hs hfr
  · obtain ⟨V', hV', hr⟩ := hR.step_left h hs hfr
    exact ⟨V', SetRel.strictWeakStep_subset_weakStep _ _ _ hV', Or.inl hr⟩
  · obtain ⟨V', hV', hr⟩ := hR.step_right h hs hfr
    exact ⟨V', SetRel.mem_weakStep_iff.mpr
      ⟨V, V', SetRel.tauStar_refl _ _ V, hV', SetRel.tauStar_refl _ _ V'⟩, Or.inr hr⟩

/-- Reflexivity of `PiExpands`. -/
@[refl] theorem PiExpands.refl (env : ConstEnv Name Const) (P : Proc Name Const) :
    PiExpands env P P := (Proc.EquivAlpha.refl P).piExpands env

/-- Expansion implies weak bisimilarity. -/
theorem PiExpands.piWeakBisim {P Q : Proc Name Const} (h : PiExpands env P Q) :
    PiWeakBisim env P Q := by
  rcases (piExpands_iff env P Q).mp h with ⟨R, hR, hPQ⟩
  exact (piWeakBisim_iff env P Q).mpr ⟨R ∪ R.inv, hR.isPiWeakBisimulation_union_inv, Or.inl hPQ⟩

/-- Transitivity of `PiExpands`. -/
theorem PiExpands.trans [Infinite Name] (henv : env.IsClosed) {P Q S : Proc Name Const}
    (hPQ : PiExpands env P Q) (hQS : PiExpands env Q S) : PiExpands env P S := by
  let R : SetRel (Proc Name Const) (Proc Name Const) :=
    {p | ∃ M, PiExpands env p.1 M ∧ PiExpands env M p.2}
  refine (piExpands_iff env P S).mpr ⟨R, ?_, ⟨Q, hPQ, hQS⟩⟩
  rw [isPiExpansion_iff]
  rintro A C ⟨M, hAM, hMC⟩
  refine ⟨fun μ A' hs hfr => ?_, fun μ C' hs hfr => ?_⟩
  · obtain ⟨π, _, hfixC, _, hs', hfresh⟩ := step_fresh_bn_avoid henv hs C.fn (M.fn ∪ C.fn) hfr
    rcases (piExpands_iff env A M).mp hAM with ⟨R₁, hR₁, h1⟩
    obtain ⟨M', hM', hr₁⟩ :=
      hR₁.step_left h1 hs' (fun b hb hm => hfresh b hb (Finset.mem_union_left _ hm))
    rcases (piExpands_iff env M C).mp hMC with ⟨R₂, hR₂, h2⟩
    obtain ⟨C', hC', hr₂⟩ := hR₂.strictWeakStep_left henv h2 hM'
      (fun b hb hm => hfresh b hb (Finset.mem_union_right _ hm))
    have hfixC' : ∀ x ∈ C.fn, π⁻¹ x = x := fun x hx =>
      Equiv.Perm.inv_eq_iff_eq.mpr (hfixC x hx).symm
    have hstepC : (C, C'.perm π⁻¹) ∈ SetRel.strictWeakStep (procLTS env) .tau μ :=
      strictWeakStep_of_equivAlpha (Proc.EquivAlpha.perm_of_eqOn_fn hfixC').symm
        (by simpa using strictWeakStep_procLTS_perm henv π⁻¹ hC')
    exact ⟨C'.perm π⁻¹, hstepC, M'.perm π⁻¹,
      by simpa using PiExpands.perm henv π⁻¹ ((piExpands_iff ..).mpr ⟨R₁, hR₁, hr₁⟩),
      PiExpands.perm henv π⁻¹ ((piExpands_iff ..).mpr ⟨R₂, hR₂, hr₂⟩)⟩
  · by_cases hμ : μ = .tau
    · subst hμ
      rcases (piExpands_iff env M C).mp hMC with ⟨R₂, hR₂, h2⟩
      obtain ⟨M', hM', hr₂⟩ := hR₂.step_right h2 hs (by simp)
      rcases (piExpands_iff env A M).mp hAM with ⟨R₁, hR₁, h1⟩
      obtain ⟨A', hA', hr₁⟩ := hR₁.optStep_right h1 hM' (by simp)
      exact ⟨A', hA', M',
        (piExpands_iff ..).mpr ⟨R₁, hR₁, hr₁⟩, (piExpands_iff ..).mpr ⟨R₂, hR₂, hr₂⟩⟩
    · obtain ⟨π, _, hfixA, _, hs', hfresh⟩ := step_fresh_bn_avoid henv hs A.fn (M.fn ∪ A.fn) hfr
      rcases (piExpands_iff env M C).mp hMC with ⟨R₂, hR₂, h2⟩
      obtain ⟨M', hM', hr₂⟩ :=
        hR₂.step_right h2 hs' (fun b hb hm => hfresh b hb (Finset.mem_union_left _ hm))
      rcases (piExpands_iff env A M).mp hAM with ⟨R₁, hR₁, h1⟩
      obtain ⟨A', hA', hr₁⟩ := hR₁.optStep_right h1 hM'
        (fun b hb hm => hfresh b hb (Finset.mem_union_right _ hm))
      have hμ' : μ.perm π ≠ .tau := fun h => hμ (by simpa using congrArg (Action.perm π⁻¹) h)
      rcases SetRel.mem_optStep_iff.mp hA' with hstepA' | ⟨hcontra, _⟩
      · have hfixA' : ∀ x ∈ A.fn, π⁻¹ x = x := fun x hx =>
          Equiv.Perm.inv_eq_iff_eq.mpr (hfixA x hx).symm
        have hstepA : Step env μ A (A'.perm π⁻¹) :=
          Step.alpha (Proc.EquivAlpha.perm_of_eqOn_fn hfixA').symm
            (by simpa using ((mem_procLTS_iff ..).mp hstepA').perm henv π⁻¹)
        exact ⟨A'.perm π⁻¹, SetRel.mem_optStep_of_step Action.tau ((mem_procLTS_iff ..).mpr hstepA),
          M'.perm π⁻¹, PiExpands.perm henv π⁻¹ ((piExpands_iff ..).mpr ⟨R₁, hR₁, hr₁⟩),
          by simpa using PiExpands.perm henv π⁻¹ ((piExpands_iff ..).mpr ⟨R₂, hR₂, hr₂⟩)⟩
      · exact (hμ' hcontra).elim

/-- Reflexivity of `PiContracts`. -/
@[refl] theorem PiContracts.refl (env : ConstEnv Name Const) (P : Proc Name Const) :
    PiContracts env P P := (piContracts_iff env P P).mpr (PiExpands.refl env P)

/-- Transitivity of `PiContracts`. -/
theorem PiContracts.trans [Infinite Name] (henv : env.IsClosed) {P Q S : Proc Name Const}
    (hPQ : PiContracts env P Q) (hQS : PiContracts env Q S) : PiContracts env P S :=
  (piContracts_iff env P S).mpr
    (PiExpands.trans henv ((piContracts_iff env Q S).mp hQS) ((piContracts_iff env P Q).mp hPQ))

/-- Contraction implies weak bisimilarity. -/
theorem PiContracts.piWeakBisim {P Q : Proc Name Const} (h : PiContracts env P Q) :
    PiWeakBisim env P Q := by
  rcases (piWeakBisim_iff env Q P).mp ((piContracts_iff env P Q).mp h).piWeakBisim with ⟨R, hR, hQP⟩
  exact (piWeakBisim_iff env P Q).mpr ⟨R, hR, hR.symm hQP⟩

/-- Reflexivity of `PiWeakBisim`. -/
@[refl] theorem PiWeakBisim.refl (env : ConstEnv Name Const) (P : Proc Name Const) :
    PiWeakBisim env P P := (Proc.EquivAlpha.refl P).piWeakBisim env

/-- Symmetry of `PiWeakBisim`. -/
@[symm] theorem PiWeakBisim.symm {P Q : Proc Name Const} (h : PiWeakBisim env P Q) :
    PiWeakBisim env Q P := by
  rcases (piWeakBisim_iff env P Q).mp h with ⟨R, hR, hPQ⟩
  exact (piWeakBisim_iff env Q P).mpr ⟨R, hR, hR.symm hPQ⟩

/-- Transitivity of `PiWeakBisim`. -/
theorem PiWeakBisim.trans [Infinite Name] (henv : env.IsClosed) {P Q S : Proc Name Const}
    (hPQ : PiWeakBisim env P Q) (hQS : PiWeakBisim env Q S) : PiWeakBisim env P S := by
  let R : SetRel (Proc Name Const) (Proc Name Const) :=
    {p | ∃ M, PiWeakBisim env p.1 M ∧ PiWeakBisim env M p.2}
  refine (piWeakBisim_iff env P S).mpr ⟨R, (isPiWeakBisimulation_iff ..).mpr
    ⟨⟨by rintro A B ⟨M, h1, h2⟩; exact ⟨M, h2.symm, h1.symm⟩⟩, ?_⟩, ⟨Q, hPQ, hQS⟩⟩
  rintro A C ⟨M, hAM, hMC⟩ μ A' hs hfr
  by_cases hμ : μ = .tau
  · subst hμ
    rcases (piWeakBisim_iff env A M).mp hAM with ⟨R₁, hR₁, h1⟩
    obtain ⟨M', hM', hr₁⟩ := hR₁.step h1 hs (by simp)
    rcases (piWeakBisim_iff env M C).mp hMC with ⟨R₂, hR₂, h2⟩
    obtain ⟨C', hC', hr₂⟩ := hR₂.weakStep henv h2 hM' (by simp)
    exact ⟨C', hC', M',
      (piWeakBisim_iff ..).mpr ⟨R₁, hR₁, hr₁⟩, (piWeakBisim_iff ..).mpr ⟨R₂, hR₂, hr₂⟩⟩
  · obtain ⟨π, _, hfixC, _, hs', hfresh⟩ := step_fresh_bn_avoid henv hs C.fn (M.fn ∪ C.fn) hfr
    rcases (piWeakBisim_iff env A M).mp hAM with ⟨R₁, hR₁, h1⟩
    obtain ⟨M', hM', hr₁⟩ :=
      hR₁.step h1 hs' (fun b hb hm => hfresh b hb (Finset.mem_union_left _ hm))
    rcases (piWeakBisim_iff env M C).mp hMC with ⟨R₂, hR₂, h2⟩
    obtain ⟨C', hC', hr₂⟩ := hR₂.weakStep henv h2 hM'
      (fun b hb hm => hfresh b hb (Finset.mem_union_right _ hm))
    have hfixC' : ∀ x ∈ C.fn, π⁻¹ x = x := fun x hx =>
      Equiv.Perm.inv_eq_iff_eq.mpr (hfixC x hx).symm
    have hstepC : (C, C'.perm π⁻¹) ∈ SetRel.weakStep (procLTS env) .tau μ :=
      weakStep_of_equivAlpha_of_ne hμ (Proc.EquivAlpha.perm_of_eqOn_fn hfixC').symm
        (by simpa using weakStep_procLTS_perm henv π⁻¹ hC')
    exact ⟨C'.perm π⁻¹, hstepC, M'.perm π⁻¹,
      by simpa using PiWeakBisim.perm henv π⁻¹ ((piWeakBisim_iff ..).mpr ⟨R₁, hR₁, hr₁⟩),
      PiWeakBisim.perm henv π⁻¹ ((piWeakBisim_iff ..).mpr ⟨R₂, hR₂, hr₂⟩)⟩

/-- Strong bisimilarity implies weak bisimilarity. -/
theorem PiStrongBisim.piWeakBisim {P Q : Proc Name Const} (h : PiStrongBisim env P Q) :
    PiWeakBisim env P Q := h.piExpands.piWeakBisim

/-- Divergence-respecting weak bisimilarity implies weak bisimilarity. -/
theorem PiDivWeakBisim.piWeakBisim {P Q : Proc Name Const} (h : PiDivWeakBisim env P Q) :
    PiWeakBisim env P Q := by
  rcases (piDivWeakBisim_iff env P Q).mp h with ⟨R, hR, hPQ⟩
  exact (piWeakBisim_iff env P Q).mpr ⟨R, ((isPiDivWeakBisimulation_iff ..).mp hR).1, hPQ⟩

/-- Weak bisimilarity implies well-formed weak trace equivalence under a closed environment. -/
theorem PiWeakBisim.piTraceEquiv (henv : env.IsClosed) {P Q : Proc Name Const}
    (h : PiWeakBisim env P Q) : PiTraceEquiv env P Q := by
  rw [piTraceEquiv_iff]
  rcases (piWeakBisim_iff env P Q).mp h with ⟨R, hR, hPQ⟩
  intro s hwf
  simp only [SetRel.hasWeakTrace_iff]
  constructor
  · rintro ⟨P', hP'⟩
    obtain ⟨Q', hQ', _⟩ := hR.weakWordStep henv hPQ hwf hP'
    exact ⟨Q', hQ'⟩
  · rintro ⟨Q', hQ'⟩
    have hwf' : Trace.IsWellFormed s (Q.fn ∪ P.fn) := by rwa [Finset.union_comm]
    obtain ⟨P', hP', _⟩ := hR.weakWordStep henv (hR.symm hPQ) hwf' hQ'
    exact ⟨P', hP'⟩

end PreorderAndInclusions

/-! ### Precongruence Under Parallel Composition, Restriction, and Static Contexts -/

section Precongruence

variable {Name : Type u} {Const : Type v} [DecidableEq Name] {env : ConstEnv Name Const}

/-- Simultaneous precongruence of `PiStrongBisim` under `resList` and `par`. -/
private theorem piStrongBisim_resList_par [Infinite Name] (henv : env.IsClosed)
    (cs : List Name) {P₁ P₂ Q₁ Q₂ : Proc Name Const}
    (hP : PiStrongBisim env P₁ P₂) (hQ : PiStrongBisim env Q₁ Q₂) :
    PiStrongBisim env (Proc.resList cs (.par P₁ Q₁)) (Proc.resList cs (.par P₂ Q₂)) := by
  let R : SetRel (Proc Name Const) (Proc Name Const) :=
    {p | ∃ cs P₁ P₂ Q₁ Q₂,
      p.1.EquivAlpha (Proc.resList cs (.par P₁ Q₁)) ∧
      p.2.EquivAlpha (Proc.resList cs (.par P₂ Q₂)) ∧
      PiStrongBisim env P₁ P₂ ∧ PiStrongBisim env Q₁ Q₂}
  refine (piStrongBisim_iff ..).mpr ⟨R, (isPiStrongBisimulation_iff ..).mpr ⟨⟨by
    rintro A B ⟨cs, P₁, P₂, Q₁, Q₂, hA, hB, h1, h2⟩
    exact ⟨cs, P₂, P₁, Q₂, Q₁, hB, hA, h1.symm, h2.symm⟩⟩, ?_⟩,
    ⟨cs, P₁, P₂, Q₁, Q₂, .refl _, .refl _, hP, hQ⟩⟩
  rintro A B ⟨cs, P₁, P₂, Q₁, Q₂, hA, hB, h1, h2⟩ μ A' hs hfr
  obtain ⟨cs', π, W, hcs', hB', hfr2, hW, hA'W⟩ := resList_par_step_inv henv hA hB hs hfr
  have h1' : PiStrongBisim env (P₁.perm π) (P₂.perm π) := h1.perm henv π
  have h2' : PiStrongBisim env (Q₁.perm π) (Q₂.perm π) := h2.perm henv π
  rcases Step.par_inv hW with
    ⟨U₁, hU₁, _, hWU⟩ | ⟨V₁, hV₁, _, hWV⟩ | ⟨rfl, ν, U₁, V₁, hio, hU₁, hV₁, rfl⟩
  · rcases (piStrongBisim_iff ..).mp h1' with ⟨R₁, hR₁, h1m⟩
    obtain ⟨U₂, hU₂, hr₁⟩ := hR₁.step h1m hU₁ (fun b hb => (hfr2 b hb).1)
    have hstepB : Step env μ B (Proc.resList cs' (.par U₂ (Q₂.perm π))) :=
      Step.alpha hB' (Step.resList (Step.parL hU₂ (fun b hb => (hfr2 b hb).2)) hcs')
    exact ⟨_, hstepB, cs', U₁, U₂, Q₁.perm π, Q₂.perm π,
      hA'W.trans (Proc.EquivAlpha.resList cs' hWU), .refl _,
      (piStrongBisim_iff ..).mpr ⟨R₁, hR₁, hr₁⟩, h2'⟩
  · rcases (piStrongBisim_iff ..).mp h2' with ⟨R₂, hR₂, h2m⟩
    obtain ⟨V₂, hV₂, hr₂⟩ := hR₂.step h2m hV₁ (fun b hb => (hfr2 b hb).2)
    have hstepB : Step env μ B (Proc.resList cs' (.par (P₂.perm π) V₂)) :=
      Step.alpha hB' (Step.resList (Step.parR hV₂ (fun b hb => (hfr2 b hb).1)) hcs')
    exact ⟨_, hstepB, cs', P₁.perm π, P₂.perm π, V₁, V₂,
      hA'W.trans (Proc.EquivAlpha.resList cs' hWV), .refl _, h1',
      (piStrongBisim_iff ..).mpr ⟨R₂, hR₂, hr₂⟩⟩
  · obtain ⟨ν', U₁', V₁', hio', hU₁', hV₁', hν'fr, hcomα⟩ :=
      step_com_fresh henv hU₁ hV₁ hio ((P₂.perm π).fn ∪ (Q₂.perm π).fn)
    rcases (piStrongBisim_iff ..).mp h1' with ⟨R₁, hR₁, h1m⟩
    obtain ⟨U₂, hU₂, hr₁⟩ := hR₁.step h1m hU₁'
      (fun b hb hm => hν'fr b hb (Finset.mem_union_left _ hm))
    rcases (piStrongBisim_iff ..).mp h2' with ⟨R₂, hR₂, h2m⟩
    obtain ⟨V₂, hV₂, hr₂⟩ := hR₂.step h2m hV₁'
      (fun b hb hm => hν'fr b (by simpa using hb) (Finset.mem_union_right _ hm))
    have hstepB : Step env .tau B (Proc.resList (cs' ++ ν'.bn) (.par U₂ V₂)) := by
      rw [Proc.resList_append]
      exact Step.alpha hB' (Step.resList (Step.com hU₂ hV₂ hio') (by simp))
    refine ⟨_, hstepB, cs' ++ ν'.bn, U₁', U₂, V₁', V₂, ?_, .refl _,
      (piStrongBisim_iff ..).mpr ⟨R₁, hR₁, hr₁⟩,
      (piStrongBisim_iff ..).mpr ⟨R₂, hR₂, hr₂⟩⟩
    have hres := hA'W.trans (Proc.EquivAlpha.resList cs' hcomα)
    rwa [← Proc.resList_append] at hres

/-- Precongruence of `PiStrongBisim` under parallel composition. -/
theorem PiStrongBisim.par [Infinite Name] (henv : env.IsClosed)
    {P₁ P₂ Q₁ Q₂ : Proc Name Const}
    (hP : PiStrongBisim env P₁ P₂) (hQ : PiStrongBisim env Q₁ Q₂) :
    PiStrongBisim env (.par P₁ Q₁) (.par P₂ Q₂) := by
  simpa using piStrongBisim_resList_par henv [] hP hQ

/-- Precongruence of `PiStrongBisim` under restriction. -/
theorem PiStrongBisim.res [Infinite Name] (henv : env.IsClosed) (x : Name)
    {P Q : Proc Name Const} (h : PiStrongBisim env P Q) :
    PiStrongBisim env (.res x P) (.res x Q) := by
  let R : SetRel (Proc Name Const) (Proc Name Const) :=
    {p | ∃ y P₁ Q₁, p.1.EquivAlpha (.res y P₁) ∧ p.2.EquivAlpha (.res y Q₁) ∧
      PiStrongBisim env P₁ Q₁}
  refine (piStrongBisim_iff ..).mpr ⟨R, (isPiStrongBisimulation_iff ..).mpr ⟨⟨by
    rintro A B ⟨y, P₁, Q₁, hA, hB, h1⟩; exact ⟨y, Q₁, P₁, hB, hA, h1.symm⟩⟩, ?_⟩,
    ⟨x, P, Q, .refl _, .refl _, h⟩⟩
  rintro A B ⟨y, P₁, Q₁, hA, hB, h1⟩ μ A' hs hfr
  obtain ⟨z, π, P', hz, hB', hfr2, hP', hA'P'⟩ := res_step_inv henv hA hB hs hfr
  rcases (piStrongBisim_iff ..).mp (h1.perm henv π) with ⟨R₁, hR₁, h1m⟩
  obtain ⟨Q', hQ', hr₁⟩ := hR₁.step h1m hP' hfr2
  exact ⟨.res z Q', Step.alpha hB' (Step.res hQ' hz), z, P', Q', hA'P', .refl _,
    (piStrongBisim_iff ..).mpr ⟨R₁, hR₁, hr₁⟩⟩

/-- Precongruence of `PiStrongBisim` under iterated restriction. -/
theorem PiStrongBisim.resList [Infinite Name] (henv : env.IsClosed) (cs : List Name)
    {P Q : Proc Name Const} (h : PiStrongBisim env P Q) :
    PiStrongBisim env (Proc.resList cs P) (Proc.resList cs Q) := by
  induction cs with
  | nil => rw [Proc.resList_nil, Proc.resList_nil]; exact h
  | cons c cs ih => rw [Proc.resList_cons, Proc.resList_cons]; exact PiStrongBisim.res henv c ih

/-- Precongruence of `PiStrongBisim` under static contexts. -/
theorem PiStrongBisim.staticCtx [Infinite Name] (henv : env.IsClosed)
    (C : StaticCtx Name Const) {P Q : Proc Name Const} (h : PiStrongBisim env P Q) :
    PiStrongBisim env (C.plug P) (C.plug Q) := by
  rw [StaticCtx.plug_def, StaticCtx.plug_def]
  exact PiStrongBisim.resList henv C.resNames (PiStrongBisim.par henv (.refl env C.proc) h)

/-- Simultaneous precongruence of `PiExpands` under `resList` and `par`. -/
private theorem piExpands_resList_par [Infinite Name] (henv : env.IsClosed)
    (cs : List Name) {P₁ P₂ Q₁ Q₂ : Proc Name Const}
    (hP : PiExpands env P₁ P₂) (hQ : PiExpands env Q₁ Q₂) :
    PiExpands env (Proc.resList cs (.par P₁ Q₁)) (Proc.resList cs (.par P₂ Q₂)) := by
  let R : SetRel (Proc Name Const) (Proc Name Const) :=
    {p | ∃ cs P₁ P₂ Q₁ Q₂,
      p.1.EquivAlpha (Proc.resList cs (.par P₁ Q₁)) ∧
      p.2.EquivAlpha (Proc.resList cs (.par P₂ Q₂)) ∧
      PiExpands env P₁ P₂ ∧ PiExpands env Q₁ Q₂}
  refine (piExpands_iff ..).mpr ⟨R, ?_, ⟨cs, P₁, P₂, Q₁, Q₂, .refl _, .refl _, hP, hQ⟩⟩
  rw [isPiExpansion_iff]
  rintro A B ⟨cs, P₁, P₂, Q₁, Q₂, hA, hB, h1, h2⟩
  refine ⟨fun μ A' hs hfr => ?_, fun μ B' hs hfr => ?_⟩
  · obtain ⟨cs', π, W, hcs', hB', hfr2, hW, hA'W⟩ := resList_par_step_inv henv hA hB hs hfr
    have h1' : PiExpands env (P₁.perm π) (P₂.perm π) := h1.perm henv π
    have h2' : PiExpands env (Q₁.perm π) (Q₂.perm π) := h2.perm henv π
    rcases Step.par_inv hW with
      ⟨U₁, hU₁, _, hWU⟩ | ⟨V₁, hV₁, _, hWV⟩ | ⟨rfl, ν, U₁, V₁, hio, hU₁, hV₁, rfl⟩
    · rcases (piExpands_iff ..).mp h1' with ⟨R₁, hR₁, h1m⟩
      obtain ⟨U₂, hU₂, hr₁⟩ := hR₁.step_left h1m hU₁ (fun b hb => (hfr2 b hb).1)
      have hstepB := strictWeakStep_of_equivAlpha hB'
        (strictWeakStep_resList (strictWeakStep_parL hU₂ (fun b hb => (hfr2 b hb).2)) hcs')
      exact ⟨_, hstepB, cs', U₁, U₂, Q₁.perm π, Q₂.perm π,
        hA'W.trans (Proc.EquivAlpha.resList cs' hWU), .refl _,
        (piExpands_iff ..).mpr ⟨R₁, hR₁, hr₁⟩, h2'⟩
    · rcases (piExpands_iff ..).mp h2' with ⟨R₂, hR₂, h2m⟩
      obtain ⟨V₂, hV₂, hr₂⟩ := hR₂.step_left h2m hV₁ (fun b hb => (hfr2 b hb).2)
      have hstepB := strictWeakStep_of_equivAlpha hB'
        (strictWeakStep_resList (strictWeakStep_parR hV₂ (fun b hb => (hfr2 b hb).1)) hcs')
      exact ⟨_, hstepB, cs', P₁.perm π, P₂.perm π, V₁, V₂,
        hA'W.trans (Proc.EquivAlpha.resList cs' hWV), .refl _, h1',
        (piExpands_iff ..).mpr ⟨R₂, hR₂, hr₂⟩⟩
    · obtain ⟨ν', U₁', V₁', hio', hU₁', hV₁', hν'fr, hcomα⟩ :=
        step_com_fresh henv hU₁ hV₁ hio ((P₂.perm π).fn ∪ (Q₂.perm π).fn)
      rcases (piExpands_iff ..).mp h1' with ⟨R₁, hR₁, h1m⟩
      obtain ⟨U₂, hU₂, hr₁⟩ := hR₁.step_left h1m hU₁'
        (fun b hb hm => hν'fr b hb (Finset.mem_union_left _ hm))
      rcases (piExpands_iff ..).mp h2' with ⟨R₂, hR₂, h2m⟩
      obtain ⟨V₂, hV₂, hr₂⟩ := hR₂.step_left h2m hV₁'
        (fun b hb hm => hν'fr b (by simpa using hb) (Finset.mem_union_right _ hm))
      have hstepB : (B, Proc.resList (cs' ++ ν'.bn) (.par U₂ V₂)) ∈
          SetRel.strictWeakStep (procLTS env) .tau .tau := by
        rw [Proc.resList_append]
        exact strictWeakStep_of_equivAlpha hB'
          (strictWeakStep_resList (strictWeakStep_com hU₂ hV₂ hio') (by simp))
      refine ⟨_, hstepB, cs' ++ ν'.bn, U₁', U₂, V₁', V₂, ?_, .refl _,
        (piExpands_iff ..).mpr ⟨R₁, hR₁, hr₁⟩,
        (piExpands_iff ..).mpr ⟨R₂, hR₂, hr₂⟩⟩
      have hres := hA'W.trans (Proc.EquivAlpha.resList cs' hcomα)
      rwa [← Proc.resList_append] at hres
  · obtain ⟨cs', π, W, hcs', hA', hfr1, hW, hB'W⟩ := resList_par_step_inv henv hB hA hs hfr
    have h1' : PiExpands env (P₁.perm π) (P₂.perm π) := h1.perm henv π
    have h2' : PiExpands env (Q₁.perm π) (Q₂.perm π) := h2.perm henv π
    rcases Step.par_inv hW with
      ⟨U₂, hU₂, _, hWU⟩ | ⟨V₂, hV₂, _, hWV⟩ | ⟨rfl, ν, U₂, V₂, hio, hU₂, hV₂, rfl⟩
    · rcases (piExpands_iff ..).mp h1' with ⟨R₁, hR₁, h1m⟩
      obtain ⟨U₁, hU₁, hr₁⟩ := hR₁.step_right h1m hU₂ (fun b hb => (hfr1 b hb).1)
      rcases SetRel.mem_optStep_iff.mp hU₁ with hstep | ⟨rfl, rfl⟩
      · have hstepA : Step env μ A (Proc.resList cs' (.par U₁ (Q₁.perm π))) :=
          Step.alpha hA' (Step.resList (Step.parL ((mem_procLTS_iff ..).mp hstep)
            (fun b hb => (hfr1 b hb).2)) hcs')
        exact ⟨_, SetRel.mem_optStep_of_step Action.tau ((mem_procLTS_iff ..).mpr hstepA),
          cs', U₁, U₂, Q₁.perm π, Q₂.perm π, .refl _,
          hB'W.trans (Proc.EquivAlpha.resList cs' hWU),
          (piExpands_iff ..).mpr ⟨R₁, hR₁, hr₁⟩, h2'⟩
      · exact ⟨A, SetRel.mem_optStep_tau_refl _ _ A,
          cs', P₁.perm π, U₂, Q₁.perm π, Q₂.perm π, hA',
          hB'W.trans (Proc.EquivAlpha.resList cs' hWU),
          (piExpands_iff ..).mpr ⟨R₁, hR₁, hr₁⟩, h2'⟩
    · rcases (piExpands_iff ..).mp h2' with ⟨R₂, hR₂, h2m⟩
      obtain ⟨V₁, hV₁, hr₂⟩ := hR₂.step_right h2m hV₂ (fun b hb => (hfr1 b hb).2)
      rcases SetRel.mem_optStep_iff.mp hV₁ with hstep | ⟨rfl, rfl⟩
      · have hstepA : Step env μ A (Proc.resList cs' (.par (P₁.perm π) V₁)) :=
          Step.alpha hA' (Step.resList (Step.parR ((mem_procLTS_iff ..).mp hstep)
            (fun b hb => (hfr1 b hb).1)) hcs')
        exact ⟨_, SetRel.mem_optStep_of_step Action.tau ((mem_procLTS_iff ..).mpr hstepA),
          cs', P₁.perm π, P₂.perm π, V₁, V₂, .refl _,
          hB'W.trans (Proc.EquivAlpha.resList cs' hWV), h1',
          (piExpands_iff ..).mpr ⟨R₂, hR₂, hr₂⟩⟩
      · exact ⟨A, SetRel.mem_optStep_tau_refl _ _ A,
          cs', P₁.perm π, P₂.perm π, Q₁.perm π, V₂, hA',
          hB'W.trans (Proc.EquivAlpha.resList cs' hWV), h1',
          (piExpands_iff ..).mpr ⟨R₂, hR₂, hr₂⟩⟩
    · obtain ⟨ν', U₂', V₂', hio', hU₂', hV₂', hν'fr, hcomα⟩ :=
        step_com_fresh henv hU₂ hV₂ hio ((P₁.perm π).fn ∪ (Q₁.perm π).fn)
      have hν'ne : ν' ≠ .tau := (Action.isVisible_iff ν').mp hio'.isVisible
      have hν'cne : ν'.comp ≠ .tau := (Action.isVisible_iff ν'.comp).mp
        ((Action.comp_isIO ν').mpr hio').isVisible
      rcases (piExpands_iff ..).mp h1' with ⟨R₁, hR₁, h1m⟩
      obtain ⟨U₁, hU₁, hr₁⟩ := hR₁.step_right h1m hU₂'
        (fun b hb hm => hν'fr b hb (Finset.mem_union_left _ hm))
      rcases SetRel.mem_optStep_iff.mp hU₁ with hstepU₁ | ⟨hcontra, _⟩
      · rcases (piExpands_iff ..).mp h2' with ⟨R₂, hR₂, h2m⟩
        obtain ⟨V₁, hV₁, hr₂⟩ := hR₂.step_right h2m hV₂'
          (fun b hb hm => hν'fr b (by simpa using hb) (Finset.mem_union_right _ hm))
        rcases SetRel.mem_optStep_iff.mp hV₁ with hstepV₁ | ⟨hcontra, _⟩
        · have hstepA : Step env .tau A (Proc.resList (cs' ++ ν'.bn) (.par U₁ V₁)) := by
            rw [Proc.resList_append]
            exact Step.alpha hA' (Step.resList (Step.com ((mem_procLTS_iff ..).mp hstepU₁)
              ((mem_procLTS_iff ..).mp hstepV₁) hio') (by simp))
          refine ⟨_, SetRel.mem_optStep_of_step Action.tau ((mem_procLTS_iff ..).mpr hstepA),
            cs' ++ ν'.bn, U₁, U₂', V₁, V₂', .refl _, ?_,
            (piExpands_iff ..).mpr ⟨R₁, hR₁, hr₁⟩,
            (piExpands_iff ..).mpr ⟨R₂, hR₂, hr₂⟩⟩
          have hres := hB'W.trans (Proc.EquivAlpha.resList cs' hcomα)
          rwa [← Proc.resList_append] at hres
        · exact (hν'cne hcontra).elim
      · exact (hν'ne hcontra).elim

/-- Precongruence of `PiExpands` under parallel composition. -/
theorem PiExpands.par [Infinite Name] (henv : env.IsClosed) {P₁ P₂ Q₁ Q₂ : Proc Name Const}
    (hP : PiExpands env P₁ P₂) (hQ : PiExpands env Q₁ Q₂) :
    PiExpands env (.par P₁ Q₁) (.par P₂ Q₂) := by
  simpa using piExpands_resList_par henv [] hP hQ

/-- Precongruence of `PiExpands` under restriction. -/
theorem PiExpands.res [Infinite Name] (henv : env.IsClosed) (x : Name)
    {P Q : Proc Name Const} (h : PiExpands env P Q) :
    PiExpands env (.res x P) (.res x Q) := by
  let R : SetRel (Proc Name Const) (Proc Name Const) :=
    {p | ∃ y P₁ Q₁, p.1.EquivAlpha (.res y P₁) ∧ p.2.EquivAlpha (.res y Q₁) ∧
      PiExpands env P₁ Q₁}
  refine (piExpands_iff ..).mpr ⟨R, ?_, ⟨x, P, Q, .refl _, .refl _, h⟩⟩
  rw [isPiExpansion_iff]
  rintro A B ⟨y, P₁, Q₁, hA, hB, h1⟩
  refine ⟨fun μ A' hs hfr => ?_, fun μ B' hs hfr => ?_⟩
  · obtain ⟨z, π, P', hz, hB', hfr2, hP', hA'P'⟩ := res_step_inv henv hA hB hs hfr
    rcases (piExpands_iff ..).mp (h1.perm henv π) with ⟨R₁, hR₁, h1m⟩
    obtain ⟨Q', hQ', hr₁⟩ := hR₁.step_left h1m hP' hfr2
    have hstepB := strictWeakStep_of_equivAlpha hB'
      (by simpa [Proc.resList_cons, Proc.resList_nil] using
        (strictWeakStep_resList hQ' (cs := [z]) (by simpa using hz)))
    exact ⟨_, hstepB, z, P', Q', hA'P', .refl _, (piExpands_iff ..).mpr ⟨R₁, hR₁, hr₁⟩⟩
  · obtain ⟨z, π, Q', hz, hA', hfr1, hQ', hB'Q'⟩ := res_step_inv henv hB hA hs hfr
    rcases (piExpands_iff ..).mp (h1.perm henv π) with ⟨R₁, hR₁, h1m⟩
    obtain ⟨P', hP', hr₁⟩ := hR₁.step_right h1m hQ' hfr1
    rcases SetRel.mem_optStep_iff.mp hP' with hstep | ⟨rfl, rfl⟩
    · have hstepA : Step env μ A (.res z P') :=
        Step.alpha hA' (Step.res ((mem_procLTS_iff ..).mp hstep) hz)
      exact ⟨_, SetRel.mem_optStep_of_step Action.tau ((mem_procLTS_iff ..).mpr hstepA),
        z, P', Q', .refl _, hB'Q', (piExpands_iff ..).mpr ⟨R₁, hR₁, hr₁⟩⟩
    · exact ⟨A, SetRel.mem_optStep_tau_refl _ _ A,
        z, P₁.perm π, Q', hA', hB'Q', (piExpands_iff ..).mpr ⟨R₁, hR₁, hr₁⟩⟩

/-- Precongruence of `PiExpands` under iterated restriction. -/
theorem PiExpands.resList [Infinite Name] (henv : env.IsClosed) (cs : List Name)
    {P Q : Proc Name Const} (h : PiExpands env P Q) :
    PiExpands env (Proc.resList cs P) (Proc.resList cs Q) := by
  induction cs with
  | nil => rw [Proc.resList_nil, Proc.resList_nil]; exact h
  | cons c cs ih => rw [Proc.resList_cons, Proc.resList_cons]; exact PiExpands.res henv c ih

/-- Precongruence of `PiExpands` under static contexts. -/
theorem PiExpands.staticCtx [Infinite Name] (henv : env.IsClosed)
    (C : StaticCtx Name Const) {P Q : Proc Name Const} (h : PiExpands env P Q) :
    PiExpands env (C.plug P) (C.plug Q) := by
  rw [StaticCtx.plug_def, StaticCtx.plug_def]
  exact PiExpands.resList henv C.resNames (PiExpands.par henv (.refl env C.proc) h)

/-- Precongruence of `PiContracts` under parallel composition. -/
theorem PiContracts.par [Infinite Name] (henv : env.IsClosed) {P₁ P₂ Q₁ Q₂ : Proc Name Const}
    (hP : PiContracts env P₁ P₂) (hQ : PiContracts env Q₁ Q₂) :
    PiContracts env (.par P₁ Q₁) (.par P₂ Q₂) :=
  (piContracts_iff ..).mpr
    (PiExpands.par henv ((piContracts_iff ..).mp hP) ((piContracts_iff ..).mp hQ))

/-- Precongruence of `PiContracts` under restriction. -/
theorem PiContracts.res [Infinite Name] (henv : env.IsClosed) (x : Name)
    {P Q : Proc Name Const} (h : PiContracts env P Q) :
    PiContracts env (.res x P) (.res x Q) :=
  (piContracts_iff ..).mpr (PiExpands.res henv x ((piContracts_iff ..).mp h))

/-- Precongruence of `PiContracts` under iterated restriction. -/
theorem PiContracts.resList [Infinite Name] (henv : env.IsClosed) (cs : List Name)
    {P Q : Proc Name Const} (h : PiContracts env P Q) :
    PiContracts env (Proc.resList cs P) (Proc.resList cs Q) :=
  (piContracts_iff ..).mpr (PiExpands.resList henv cs ((piContracts_iff ..).mp h))

/-- Precongruence of `PiContracts` under static contexts. -/
theorem PiContracts.staticCtx [Infinite Name] (henv : env.IsClosed)
    (C : StaticCtx Name Const) {P Q : Proc Name Const} (h : PiContracts env P Q) :
    PiContracts env (C.plug P) (C.plug Q) :=
  (piContracts_iff ..).mpr (PiExpands.staticCtx henv C ((piContracts_iff ..).mp h))

/-- Simultaneous precongruence of `PiWeakBisim` under `resList` and `par`. -/
private theorem piWeakBisim_resList_par [Infinite Name] (henv : env.IsClosed)
    (cs : List Name) {P₁ P₂ Q₁ Q₂ : Proc Name Const}
    (hP : PiWeakBisim env P₁ P₂) (hQ : PiWeakBisim env Q₁ Q₂) :
    PiWeakBisim env (Proc.resList cs (.par P₁ Q₁)) (Proc.resList cs (.par P₂ Q₂)) := by
  let R : SetRel (Proc Name Const) (Proc Name Const) :=
    {p | ∃ cs P₁ P₂ Q₁ Q₂,
      p.1.EquivAlpha (Proc.resList cs (.par P₁ Q₁)) ∧
      p.2.EquivAlpha (Proc.resList cs (.par P₂ Q₂)) ∧
      PiWeakBisim env P₁ P₂ ∧ PiWeakBisim env Q₁ Q₂}
  refine (piWeakBisim_iff ..).mpr ⟨R, (isPiWeakBisimulation_iff ..).mpr ⟨⟨by
    rintro A B ⟨cs, P₁, P₂, Q₁, Q₂, hA, hB, h1, h2⟩
    exact ⟨cs, P₂, P₁, Q₂, Q₁, hB, hA, h1.symm, h2.symm⟩⟩, ?_⟩,
    ⟨cs, P₁, P₂, Q₁, Q₂, .refl _, .refl _, hP, hQ⟩⟩
  rintro A B ⟨cs, P₁, P₂, Q₁, Q₂, hA, hB, h1, h2⟩ μ A' hs hfr
  obtain ⟨cs', π, W, hcs', hB', hfr2, hW, hA'W⟩ := resList_par_step_inv henv hA hB hs hfr
  have h1' : PiWeakBisim env (P₁.perm π) (P₂.perm π) := h1.perm henv π
  have h2' : PiWeakBisim env (Q₁.perm π) (Q₂.perm π) := h2.perm henv π
  rcases Step.par_inv hW with
    ⟨U₁, hU₁, _, hWU⟩ | ⟨V₁, hV₁, _, hWV⟩ | ⟨rfl, ν, U₁, V₁, hio, hU₁, hV₁, rfl⟩
  · rcases (piWeakBisim_iff ..).mp h1' with ⟨R₁, hR₁, h1m⟩
    obtain ⟨U₂, hU₂, hr₁⟩ := hR₁.step h1m hU₁ (fun b hb => (hfr2 b hb).1)
    rcases SetRel.mem_weakStep_iff_strictWeakStep_or_eq_tau.mp
        (weakStep_resList (weakStep_parL hU₂ (fun b hb => (hfr2 b hb).2)) hcs') with
      hstr | ⟨rfl, heq⟩
    · exact ⟨_, SetRel.strictWeakStep_subset_weakStep _ _ _ (strictWeakStep_of_equivAlpha hB' hstr),
        cs', U₁, U₂, Q₁.perm π, Q₂.perm π,
        hA'W.trans (Proc.EquivAlpha.resList cs' hWU), .refl _,
        (piWeakBisim_iff ..).mpr ⟨R₁, hR₁, hr₁⟩, h2'⟩
    · exact ⟨B, SetRel.mem_weakStep_tau_iff.mpr (SetRel.tauStar_refl _ _ B),
        cs', U₁, U₂, Q₁.perm π, Q₂.perm π,
        hA'W.trans (Proc.EquivAlpha.resList cs' hWU), heq.symm ▸ hB',
        (piWeakBisim_iff ..).mpr ⟨R₁, hR₁, hr₁⟩, h2'⟩
  · rcases (piWeakBisim_iff ..).mp h2' with ⟨R₂, hR₂, h2m⟩
    obtain ⟨V₂, hV₂, hr₂⟩ := hR₂.step h2m hV₁ (fun b hb => (hfr2 b hb).2)
    rcases SetRel.mem_weakStep_iff_strictWeakStep_or_eq_tau.mp
        (weakStep_resList (weakStep_parR hV₂ (fun b hb => (hfr2 b hb).1)) hcs') with
      hstr | ⟨rfl, heq⟩
    · exact ⟨_, SetRel.strictWeakStep_subset_weakStep _ _ _ (strictWeakStep_of_equivAlpha hB' hstr),
        cs', P₁.perm π, P₂.perm π, V₁, V₂,
        hA'W.trans (Proc.EquivAlpha.resList cs' hWV), .refl _, h1',
        (piWeakBisim_iff ..).mpr ⟨R₂, hR₂, hr₂⟩⟩
    · exact ⟨B, SetRel.mem_weakStep_tau_iff.mpr (SetRel.tauStar_refl _ _ B),
        cs', P₁.perm π, P₂.perm π, V₁, V₂,
        hA'W.trans (Proc.EquivAlpha.resList cs' hWV), heq.symm ▸ hB', h1',
        (piWeakBisim_iff ..).mpr ⟨R₂, hR₂, hr₂⟩⟩
  · obtain ⟨ν', U₁', V₁', hio', hU₁', hV₁', hν'fr, hcomα⟩ :=
      step_com_fresh henv hU₁ hV₁ hio ((P₂.perm π).fn ∪ (Q₂.perm π).fn)
    have hν'ne : ν' ≠ .tau := (Action.isVisible_iff ν').mp hio'.isVisible
    have hν'cne : ν'.comp ≠ .tau := (Action.isVisible_iff ν'.comp).mp
      ((Action.comp_isIO ν').mpr hio').isVisible
    rcases (piWeakBisim_iff ..).mp h1' with ⟨R₁, hR₁, h1m⟩
    obtain ⟨U₂, hU₂, hr₁⟩ := hR₁.step h1m hU₁'
      (fun b hb hm => hν'fr b hb (Finset.mem_union_left _ hm))
    rw [← SetRel.strictWeakStep_eq_weakStep_of_ne (procLTS env) hν'ne] at hU₂
    rcases (piWeakBisim_iff ..).mp h2' with ⟨R₂, hR₂, h2m⟩
    obtain ⟨V₂, hV₂, hr₂⟩ := hR₂.step h2m hV₁'
      (fun b hb hm => hν'fr b (by simpa using hb) (Finset.mem_union_right _ hm))
    rw [← SetRel.strictWeakStep_eq_weakStep_of_ne (procLTS env) hν'cne] at hV₂
    have hstepB : (B, Proc.resList (cs' ++ ν'.bn) (.par U₂ V₂)) ∈
        SetRel.weakStep (procLTS env) .tau .tau := by
      rw [Proc.resList_append]
      exact SetRel.strictWeakStep_subset_weakStep _ _ _
        (strictWeakStep_of_equivAlpha hB'
          (strictWeakStep_resList (strictWeakStep_com hU₂ hV₂ hio') (by simp)))
    refine ⟨_, hstepB, cs' ++ ν'.bn, U₁', U₂, V₁', V₂, ?_, .refl _,
      (piWeakBisim_iff ..).mpr ⟨R₁, hR₁, hr₁⟩,
      (piWeakBisim_iff ..).mpr ⟨R₂, hR₂, hr₂⟩⟩
    have hres := hA'W.trans (Proc.EquivAlpha.resList cs' hcomα)
    rwa [← Proc.resList_append] at hres

/-- Precongruence of `PiWeakBisim` under parallel composition. -/
theorem PiWeakBisim.par [Infinite Name] (henv : env.IsClosed) {P₁ P₂ Q₁ Q₂ : Proc Name Const}
    (hP : PiWeakBisim env P₁ P₂) (hQ : PiWeakBisim env Q₁ Q₂) :
    PiWeakBisim env (.par P₁ Q₁) (.par P₂ Q₂) := by
  simpa using piWeakBisim_resList_par henv [] hP hQ

/-- Precongruence of `PiWeakBisim` under restriction. -/
theorem PiWeakBisim.res [Infinite Name] (henv : env.IsClosed) (x : Name)
    {P Q : Proc Name Const} (h : PiWeakBisim env P Q) :
    PiWeakBisim env (.res x P) (.res x Q) := by
  let R : SetRel (Proc Name Const) (Proc Name Const) :=
    {p | ∃ y P₁ Q₁, p.1.EquivAlpha (.res y P₁) ∧ p.2.EquivAlpha (.res y Q₁) ∧
      PiWeakBisim env P₁ Q₁}
  refine (piWeakBisim_iff ..).mpr ⟨R, (isPiWeakBisimulation_iff ..).mpr ⟨⟨by
    rintro A B ⟨y, P₁, Q₁, hA, hB, h1⟩; exact ⟨y, Q₁, P₁, hB, hA, h1.symm⟩⟩, ?_⟩,
    ⟨x, P, Q, .refl _, .refl _, h⟩⟩
  rintro A B ⟨y, P₁, Q₁, hA, hB, h1⟩ μ A' hs hfr
  obtain ⟨z, π, P', hz, hB', hfr2, hP', hA'P'⟩ := res_step_inv henv hA hB hs hfr
  rcases (piWeakBisim_iff ..).mp (h1.perm henv π) with ⟨R₁, hR₁, h1m⟩
  obtain ⟨Q', hQ', hr₁⟩ := hR₁.step h1m hP' hfr2
  rcases SetRel.mem_weakStep_iff_strictWeakStep_or_eq_tau.mp
      (weakStep_resList hQ' (cs := [z]) (by simpa using hz)) with hstr | ⟨rfl, heq⟩
  · have hstepB := SetRel.strictWeakStep_subset_weakStep _ _ _
      (strictWeakStep_of_equivAlpha hB' (by simpa [Proc.resList_cons, Proc.resList_nil] using hstr))
    exact ⟨_, hstepB, z, P', Q', hA'P', .refl _, (piWeakBisim_iff ..).mpr ⟨R₁, hR₁, hr₁⟩⟩
  · have hB'' : B.EquivAlpha (.res z Q') := by
      rw [← Proc.resList_nil Q', ← Proc.resList_cons, ← heq, Proc.resList_cons, Proc.resList_nil]
      exact hB'
    exact ⟨B, SetRel.mem_weakStep_tau_iff.mpr (SetRel.tauStar_refl _ _ B),
      z, P', Q', hA'P', hB'', (piWeakBisim_iff ..).mpr ⟨R₁, hR₁, hr₁⟩⟩

/-- Precongruence of `PiWeakBisim` under iterated restriction. -/
theorem PiWeakBisim.resList [Infinite Name] (henv : env.IsClosed) (cs : List Name)
    {P Q : Proc Name Const} (h : PiWeakBisim env P Q) :
    PiWeakBisim env (Proc.resList cs P) (Proc.resList cs Q) := by
  induction cs with
  | nil => rw [Proc.resList_nil, Proc.resList_nil]; exact h
  | cons c cs ih => rw [Proc.resList_cons, Proc.resList_cons]; exact PiWeakBisim.res henv c ih

/-- Precongruence of `PiWeakBisim` under static contexts. -/
theorem PiWeakBisim.staticCtx [Infinite Name] (henv : env.IsClosed)
    (C : StaticCtx Name Const) {P Q : Proc Name Const} (h : PiWeakBisim env P Q) :
    PiWeakBisim env (C.plug P) (C.plug Q) := by
  rw [StaticCtx.plug_def, StaticCtx.plug_def]
  exact PiWeakBisim.resList henv C.resNames (PiWeakBisim.par henv (.refl env C.proc) h)

end Precongruence

end InternalPi

end
