/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.LambdaCalculus.SillyAbstractMachine
import PaperLib.Computability.LambdaCalculus.SillyMultiTypes
import PaperLib.Computability.LambdaCalculus.SillyStructuralBisim
import PaperLib.Computability.LambdaCalculus.WeakSillyPostponement

/-!
# Implementation Theorems and Structural-Reduction Sharpness for the Silly MAM

This module proves under standard Lean axioms that the Silly Milner Abstract Machine (`sillyMAM`)
implements the weak non-erasing Silly Substitution Calculus (`StepWeakNonGC`) up to the
reflexive-transitive closure `StredStar` of structural reduction, establishes a concrete
counterexample showing that `StredStar` cannot be tightened to single-step `Stred`, and provides
positive and negative non-vacuity witnesses over `V = ℕ`.

## Main results

* `LinearSubstitutionCalculus.sillyMAM_runs_to_evals`: every Silly MAM run from an initial state
  for `t` distills to a `StepWeakNonGC`-evaluation of exact length `r.principalCount` up to
  `StredStar`.
* `LinearSubstitutionCalculus.sillyMAM_runs_to_evals_reflTransGen`: reflexive-transitive corollary
  of `sillyMAM_runs_to_evals`.
* `LinearSubstitutionCalculus.sillyMAM_evals_to_runs`: every big-step `StepWeakNonGC`-evaluation
  from a closed pure λ-term `t` to an answer `a` is implemented by a terminating Silly MAM run
  whose final state reads back to a `StredStar`-reduct of `a`.
* `LinearSubstitutionCalculus.not_sillyMAM_runs_to_evals_single_stred`: sharpness counterexample
  over `V = ℕ` proving that `StredStar` cannot be weakened to single-step `Stred`.
* `LinearSubstitutionCalculus.exists_sillyMAM_final_run_witness`,
  `LinearSubstitutionCalculus.exists_sillyMAM_not_reachable`: concrete positive and negative
  reachability witnesses over `V = ℕ`.

## References

* B. Accattoli, P. Barenbaum, and D. Mazza, *Distilling Abstract Machines (Long Version)*,
  arXiv:1406.2370 (2014).
* B. Accattoli, *Proof Nets and the Linear Substitution Calculus*, Lecture Notes in Computer
  Science, Springer, 2018, doi:10.1007/978-3-030-02508-3_3.
-/

public section

namespace LinearSubstitutionCalculus

universe u

section Implementation

variable {V : Type u} [DecidableEq V] [Infinite V]

private theorem nStep_to_relPow {α : Type*} {r : α → α → Prop} {n : ℕ} {a b : α}
    (h : Relation.NStep r n a b) : Relation.RelPow r n a b := by
  induction h with
  | refl => exact .zero _
  | head h₁ _ ih => exact .succ h₁ ih

/-- **Runs to small-step evaluations** (exact step count): any Silly MAM run from an initial
state for `t` distills to a `StepWeakNonGC`-evaluation of exact length `r.principalCount` up
to `StredStar`. -/
theorem sillyMAM_runs_to_evals {t : Term V} {s s' : SillyMAMState V}
    (hinit : (sillyMAM (V := V)).init t s) (r : (sillyMAM (V := V)).Run s s') :
    ∃ m : Term V, Relation.RelPow StepWeakNonGC r.principalCount t m ∧
      StredStar m (decodeState s') := by
  have hprin : ∀ {l : SillyMAMLabel} {s₁ s₂ : SillyMAMState V},
      (sillyMAM (V := V)).IsReachable s₁ → (sillyMAM (V := V)).isPrincipal l = true →
      (sillyMAM (V := V)).step l s₁ s₂ →
      ∃ c', StepWeakNonGC ((sillyMAM (V := V)).readback s₁) c' ∧
        StredStar c' ((sillyMAM (V := V)).readback s₂) := by
    intro l s₁ s₂ hreach hp hstep
    simp only [sillyMAM_readback]
    cases l with
    | sea1 | sea2 => simp at hp
    | m =>
      rcases sillyMAM_projection_m hreach hstep with ⟨m, hm, hst⟩
      exact ⟨m, stepWeakNonGC_iff.mpr (Or.inl hm), StredStar.single hst⟩
    | e =>
      exact ⟨decodeState s₂, stepWeakNonGC_iff.mpr (Or.inr (sillyMAM_projection_e hreach hstep)),
        StredStar.refl _⟩
  have hsearch : ∀ {l : SillyMAMLabel} {s₁ s₂ : SillyMAMState V},
      (sillyMAM (V := V)).IsReachable s₁ → (sillyMAM (V := V)).isPrincipal l = false →
      (sillyMAM (V := V)).step l s₁ s₂ →
      (sillyMAM (V := V)).readback s₁ = (sillyMAM (V := V)).readback s₂ := by
    intro l s₁ s₂ _ hp hstep
    simp only [sillyMAM_readback]
    exact sillyMAM_search_transparency
      ((AbstractMachine.searchStep_iff sillyMAM).mpr ⟨l, hp, hstep⟩)
  rcases r.exists_nStep_of_init StepWeakNonGC StredStar StredStar.refl
    (fun h₁ h₂ ↦ h₁.trans h₂)
    (fun hs hstep ↦ hs.bisim_stepWeakNonGC_right hstep)
    hprin hsearch hinit with ⟨m, hn, hst⟩
  exact ⟨m, nStep_to_relPow hn, by simpa only [sillyMAM_readback] using hst⟩

/-- Reflexive-transitive corollary of `sillyMAM_runs_to_evals`. -/
theorem sillyMAM_runs_to_evals_reflTransGen {t : Term V} {s s' : SillyMAMState V}
    (hinit : (sillyMAM (V := V)).init t s) (r : (sillyMAM (V := V)).Run s s') :
    ∃ m : Term V, Relation.ReflTransGen StepWeakNonGC t m ∧ StredStar m (decodeState s') := by
  rcases sillyMAM_runs_to_evals hinit r with ⟨m, hn, hst⟩
  exact ⟨m, hn.reflTransGen, hst⟩

private theorem relPow_stepWeakNonGC_to_weakSSCSeq {k : ℕ} {t t' : Term V}
    (h : Relation.RelPow StepWeakNonGC k t t') :
    ∃ d : WeakSSCSeq t t', d.countLabel (· ≠ .gcv) = k := by
  induction h with
  | zero a => exact ⟨.nil a, by simp⟩
  | succ hstep _ ih =>
    rcases ih with ⟨d, hd⟩
    rcases stepWeakNonGC_iff.mp hstep with hm | he
    · refine ⟨.cons (l := .mult) ((stepWeakSSCLabeled_mult _ _).mpr hm) d, ?_⟩
      simp [Relation.LabeledSeq.countLabel_cons, hd, Nat.add_comm]
    · refine ⟨.cons (l := .exp) ((stepWeakSSCLabeled_exp _ _).mpr he) d, ?_⟩
      simp [Relation.LabeledSeq.countLabel_cons, hd, Nat.add_comm]

private theorem typable_of_reflTransGen_stepWeakNonGC {t a : Term V}
    (heval : Relation.ReflTransGen StepWeakNonGC t a)
    (ha : MultiTypes.Typable (0 : MultiTypes.TypeCtx V) a (.linear .norm)) :
    MultiTypes.Typable (0 : MultiTypes.TypeCtx V) t (.linear .norm) := by
  induction heval using Relation.ReflTransGen.head_induction_on with
  | refl => exact ha
  | head hstep _ ih =>
    rcases stepWeakNonGC_iff.mp hstep with hm | he
    · exact MultiTypes.SillyMultiDerivation.weak_subject_expansion_mult hm ih
    · exact MultiTypes.SillyMultiDerivation.weak_subject_expansion_exp he ih

omit [Infinite V] in
private theorem exists_searchRun_of_reflTransGen {s₁ s₂ : SillyMAMState V}
    (h : Relation.ReflTransGen (sillyMAM (V := V)).searchStep s₁ s₂) :
    ∃ r : (sillyMAM (V := V)).Run s₁ s₂, r.principalCount = 0 := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨.nil _, by simp⟩
  | head hstep _ ih =>
    rcases (AbstractMachine.searchStep_iff sillyMAM).mp hstep with ⟨l, hl, hst⟩
    rcases ih with ⟨r, hr⟩
    exact ⟨.cons hst r, by
      simp only [AbstractMachine.Run.principalCount_cons, hl, Bool.false_eq_true, ↓reduceIte, hr]⟩

omit [Infinite V] in
private theorem exists_final_or_principal_extension {s s₁ : SillyMAMState V}
    (r : (sillyMAM (V := V)).Run s s₁) :
    (∃ (s' : SillyMAMState V) (_ : (sillyMAM (V := V)).Run s s'),
        (sillyMAM (V := V)).IsFinal s') ∨
      (∃ (s₃ : SillyMAMState V) (r' : (sillyMAM (V := V)).Run s s₃),
        r'.principalCount = r.principalCount + 1) := by
  obtain ⟨s₂, hsea_rtc, hsea_nf⟩ :=
    Relation.exists_hasNormalForm_of_isTerminating (sillyMAM_search_terminating (V := V)) s₁
  obtain ⟨r_sea, hr_sea⟩ := exists_searchRun_of_reflTransGen hsea_rtc
  let r₁₂ : (sillyMAM (V := V)).Run s s₂ := r.append r_sea
  have hr₁₂ : r₁₂.principalCount = r.principalCount := by
    simp only [r₁₂, AbstractMachine.Run.principalCount_append, hr_sea, add_zero]
  by_cases hfin : (sillyMAM (V := V)).IsFinal s₂
  · exact Or.inl ⟨s₂, r₁₂, hfin⟩
  · have hnot := AbstractMachine.isFinal_iff_no_principal_and_no_search.not.mp hfin
    have hex : ∃ s₃, (sillyMAM (V := V)).principalStep s₂ s₃ := by
      by_contra hno_p
      push Not at hno_p
      exact hnot ⟨hno_p, hsea_nf⟩
    rcases hex with ⟨s₃, hpstep⟩
    rcases (AbstractMachine.principalStep_iff sillyMAM).mp hpstep with ⟨l, hl, hst⟩
    let r₁₃ : (sillyMAM (V := V)).Run s s₃ := r₁₂.append (.cons hst (.nil s₃))
    refine Or.inr ⟨s₃, r₁₃, ?_⟩
    simp only [r₁₃, AbstractMachine.Run.principalCount_append,
      AbstractMachine.Run.principalCount_cons, AbstractMachine.Run.principalCount_nil,
      hl, ↓reduceIte, hr₁₂]

/-- **Big-step evaluations to runs**: if a closed pure λ-term `t` reduces via `StepWeakNonGC` to
an answer `a`, then there exists an initial state `s` for `t` and a Silly MAM run to a final
state `s'` such that `StredStar a (decodeState s')`. -/
theorem sillyMAM_evals_to_runs {t a : Term V}
    (hcl : t.IsClosed) (hlam : t.isLambdaTerm) (ha : IsAnswer a)
    (heval : Relation.ReflTransGen StepWeakNonGC t a) :
    ∃ (s s' : SillyMAMState V) (_ : (sillyMAM (V := V)).Run s s'),
      (sillyMAM (V := V)).init t s ∧ (sillyMAM (V := V)).IsFinal s' ∧
        StredStar a (decodeState s') := by
  -- Step 1: Pick a well-bound initial state and bound principal steps via multi-type soundness.
  obtain ⟨e, hmk, hwb, _⟩ := Term.exists_wellBound_rep t ∅
  have hcl_e : e.IsClosed := (Term.isClosed_mk_iff e).mp (hmk.symm ▸ hcl)
  have hlam_e : e.isLambdaTerm := (Term.isLambdaTerm_mk e).mp (hmk.symm ▸ hlam)
  let s : SillyMAMState V := ⟨[], e, [], []⟩
  have hinit : (sillyMAM (V := V)).init t s :=
    (sillyMAM_init t s).mpr (sillyMAMInit_iff.mpr ⟨e, hlam_e, hcl_e, hwb, hmk, rfl⟩)
  have htyp_a : MultiTypes.Typable (0 : MultiTypes.TypeCtx V) a (.linear .norm) :=
    MultiTypes.typable_iff.mpr ⟨0, 0, MultiTypes.SillyMultiDerivation.isAnswer_typable_zero ha⟩
  have htyp_t : MultiTypes.Typable (0 : MultiTypes.TypeCtx V) t (.linear .norm) :=
    typable_of_reflTransGen_stepWeakNonGC heval htyp_a
  rcases MultiTypes.typable_iff.mp htyp_t with ⟨m₀, e₀, ⟨d⟩⟩
  let B : ℕ := m₀ + e₀
  have hbound : ∀ {s₁ : SillyMAMState V} (r : (sillyMAM (V := V)).Run s s₁),
      r.principalCount ≤ B := by
    intro s₁ r
    rcases sillyMAM_runs_to_evals hinit r with ⟨t', hpow, _⟩
    rcases relPow_stepWeakNonGC_to_weakSSCSeq hpow with ⟨dseq, hdseq⟩
    have hle := d.weak_correctness_non_gcv dseq
    omega
  -- Step 2: Reach a final state by bounded induction on the remaining principal-step budget.
  have hstep_to_final : ∀ (k : ℕ) (s₁ : SillyMAMState V) (r : (sillyMAM (V := V)).Run s s₁),
      r.principalCount + k = B →
      ∃ (s' : SillyMAMState V) (_ : (sillyMAM (V := V)).Run s s'),
        (sillyMAM (V := V)).IsFinal s' := by
    intro k
    induction k with
    | zero =>
      intro s₁ r hr
      rcases exists_final_or_principal_extension r with hfin | ⟨s₃, r', hr'⟩
      · exact hfin
      · have hle := hbound r'
        omega
    | succ k ih =>
      intro s₁ r hr
      rcases exists_final_or_principal_extension r with hfin | ⟨s₃, r', hr'⟩
      · exact hfin
      · exact ih s₃ r' (by omega)
  -- Step 3: Conclude via distillation, halting to an answer, and confluence.
  obtain ⟨s', r, hfin⟩ := hstep_to_final B s (.nil s) (by simp)
  rcases sillyMAM_runs_to_evals_reflTransGen hinit r with ⟨m', hm'_rtc, hst⟩
  have hreach' : (sillyMAM (V := V)).IsReachable s' :=
    r.isReachable_end (AbstractMachine.isReachable_of_init hinit)
  rcases sillyMAM_halt hreach' hfin with ⟨_, _, _, hans'⟩
  have hans_m' : IsAnswer m' := hst.isAnswer_iff.mpr hans'
  have hnf_a : Relation.IsNormalForm StepWeakNonGC a :=
    (isNormalForm_stepWeakNonGC_iff_isAnswer ha.ofv_eq_empty).mpr ha
  have hnf_m' : Relation.IsNormalForm StepWeakNonGC m' :=
    (isNormalForm_stepWeakNonGC_iff_isAnswer hans_m'.ofv_eq_empty).mpr hans_m'
  have heq : a = m' :=
    Relation.normalForm_unique_of_isConfluent isConfluent_stepWeakNonGC
      ⟨heval, hnf_a⟩ ⟨hm'_rtc, hnf_m'⟩
  exact ⟨s, s', r, hinit, hfin, heq ▸ hst⟩

end Implementation

/-! ## Counterexample to Single-Step `Stred` and Concrete Witnesses -/

section CounterexampleAndWitnesses

private def PreTerm.esubDepth {V : Type u} : PreTerm V → ℕ
  | .esub t _ _ => t.esubDepth + 1
  | _ => 0

private theorem PreTerm.esubDepth_perm {V : Type u} (π : Equiv.Perm V) (e : PreTerm V) :
    (e.perm π).esubDepth = e.esubDepth := by
  induction e with
  | var _ | lam _ _ | app _ _ => simp [PreTerm.esubDepth]
  | esub _ _ _ ih _ => simp [PreTerm.esubDepth, ih]

private theorem AlphaEq.esubDepth_eq {V : Type u} [DecidableEq V] [Infinite V]
    {e₁ e₂ : PreTerm V} (h : AlphaEq e₁ e₂) : e₁.esubDepth = e₂.esubDepth := by
  induction h with
  | var _ | app _ _ | lam _ _ => rfl
  | @esub _ _ _ _ _ _ L _ _ ih _ =>
    obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset L
    have h1 := ih z hz
    simp only [PreTerm.esubDepth, PreTerm.swapVar_apply, PreTerm.esubDepth_perm] at h1 ⊢
    omega

private def Term.esubDepth {V : Type u} [DecidableEq V] [Infinite V] : Term V → ℕ :=
  Quotient.lift PreTerm.esubDepth
    (fun _ _ h ↦ ((AlphaEq.setoid_r _ _).mp h).esubDepth_eq)

private theorem Term.esubDepth_mk {V : Type u} [DecidableEq V] [Infinite V] (e : PreTerm V) :
    (Term.mk e).esubDepth = e.esubDepth := by
  rw [Term.esubDepth, Term.mk_def]; rfl

private theorem Term.esubDepth_lam {V : Type u} [DecidableEq V] [Infinite V]
    (x : V) (t : Term V) : (Term.lam x t).esubDepth = 0 := by
  obtain ⟨e, rfl⟩ := Term.mk_surjective t
  rw [← Term.mk_lam, Term.esubDepth_mk]; rfl

private theorem Term.esubDepth_app {V : Type u} [DecidableEq V] [Infinite V]
    (t u : Term V) : (Term.app t u).esubDepth = 0 := by
  obtain ⟨e₁, rfl⟩ := Term.mk_surjective t; obtain ⟨e₂, rfl⟩ := Term.mk_surjective u
  rw [← Term.mk_app, Term.esubDepth_mk]; rfl

private theorem Term.esubDepth_esub {V : Type u} [DecidableEq V] [Infinite V]
    (t : Term V) (x : V) (u : Term V) :
    (Term.esub t x u).esubDepth = t.esubDepth + 1 := by
  obtain ⟨e₁, rfl⟩ := Term.mk_surjective t; obtain ⟨e₂, rfl⟩ := Term.mk_surjective u
  rw [← Term.mk_esub, Term.esubDepth_mk, Term.esubDepth_mk]; rfl

private theorem SubCtx.esubDepth_plug {V : Type u} [DecidableEq V] [Infinite V]
    (L : SubCtx V) (t u : Term V) (h : u.esubDepth = t.esubDepth + 1) :
    (L.plug u).esubDepth = (L.plug t).esubDepth + 1 := by
  induction L with
  | hole => simpa using h
  | esub _ _ _ ih =>
    simp only [SubCtx.plug_esub, Term.esubDepth_esub, ih]

private theorem StredAns.esubDepth_le {V : Type u} [DecidableEq V] [Infinite V]
    {t t' : Term V} (h : StredAns t t') : t'.esubDepth ≤ t.esubDepth + 1 := by
  rcases stredAns_iff.mp h with _ | hstep
  · omega
  · rcases subClosure_iff.mp (stepStredAns_iff.mp hstep) with ⟨L, _, _, hroot, rfl, rfl⟩
    rcases rootStredAns_iff.mp hroot with ⟨a, s, u, x, y, _, _, rfl, rfl⟩
    have hinc : (Term.esub (.esub a x s) y u).esubDepth =
        (Term.esub a x (.esub s y u)).esubDepth + 1 := by
      simp [Term.esubDepth_esub]
    rw [SubCtx.esubDepth_plug L _ _ hinc]

private def ceV1 : PreTerm ℕ := .lam 1 (.var 1)

private def ceV4 : PreTerm ℕ := .lam 4 (.var 4)

private def ceV5 : PreTerm ℕ := .lam 5 (.var 5)

private def ceV6 : PreTerm ℕ := .lam 6 (.var 6)

private def ceU0 : PreTerm ℕ := .app (.lam 2 (.app (.lam 3 (.var 3)) ceV4)) ceV5

private def ceE0 : PreTerm ℕ := .app (.lam 0 ceV1) ceU0

/-- Outer shape preserved by all non-erasing weak and applicative structural reducts of `ceE0`. -/
private def CeGood (m : Term ℕ) : Prop :=
  (∃ u, m = .app (.lam 0 (Term.mk ceV1)) u) ∨ (∃ u, m = .esub (Term.mk ceV1) 0 u)

private theorem ce_alpha_v4_v6 : AlphaEq ceV4 ceV6 := by
  simpa [ceV4, ceV6, PreTerm.swapVar_var] using
    AlphaEq.lam_swap (4 : ℕ) 6 (.var 4) (Or.inr (by simp))

private theorem ce_good_stepWeakMult {m m' : Term ℕ}
    (hgood : CeGood m) (hstep : StepWeakMult m m') : CeGood m' := by
  have hno_lam : ∀ (x : ℕ) (t r' : Term ℕ), ¬ RootMult (.lam x t) r' := by
    rintro x t r' h
    rcases rootMult_iff.mp h with ⟨_, _, _, w, _, heq, _⟩
    exact Term.lam_ne_app x t _ w heq
  rcases hgood with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · rcases WeakClosure.app_iff.mp (stepWeakMult_iff.mp hstep) with
      hroot | ⟨_, ht₁, _⟩ | ⟨u₁, _, rfl⟩
    · rcases rootMult_iff.mp hroot with ⟨L, _, _, _, _, heq, rfl⟩
      rcases Term.app_inj.mp heq with ⟨hL, rfl⟩
      cases L with
      | hole =>
        simp only [SubCtx.plug_hole] at hL ⊢
        have hlam_eq := Term.lam_eq_lam_iff.mp hL.symm
        exact Or.inr ⟨u, Term.esub_eq_esub_iff.mpr ⟨rfl, hlam_eq⟩⟩
      | esub _ _ _ =>
        simp only [SubCtx.plug_esub] at hL
        exact absurd hL (Term.lam_ne_esub _ _ _ _ _)
    · exact absurd ht₁ (WeakClosure.not_lam hno_lam _ _ _)
    · exact Or.inl ⟨u₁, rfl⟩
  · rcases (WeakClosure.esub_iff (fun π _ _ h ↦ h.perm π) (fun _ _ h ↦ h.fv_subset)).mp
      (stepWeakMult_iff.mp hstep) with hroot | ⟨_, ht₁, _⟩ | ⟨u₁, _, rfl⟩
    · rcases rootMult_iff.mp hroot with ⟨_, _, _, _, _, heq, _⟩
      exact absurd heq (Term.esub_ne_app _ _ _ _ _)
    · rw [ceV1, Term.mk_lam] at ht₁
      exact absurd ht₁ (WeakClosure.not_lam hno_lam _ _ _)
    · exact Or.inr ⟨u₁, rfl⟩

private theorem ce_good_stepWeakExp {m m' : Term ℕ}
    (hgood : CeGood m) (hstep : StepWeakExp m m') : CeGood m' := by
  have hno_lam : ∀ (x : ℕ) (t r' : Term ℕ), ¬ RootExp (fun _ ↦ True) (.lam x t) r' := by
    rintro x t r' h
    rcases rootExp_iff.mp h with ⟨_, y, w, _, _, _, heq, _⟩
    exact Term.lam_ne_esub x t _ y w heq
  rcases hgood with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · rcases WeakClosure.app_iff.mp (stepWeakExp_iff.mp hstep) with
      hroot | ⟨_, ht₁, _⟩ | ⟨u₁, _, rfl⟩
    · rcases rootExp_iff.mp hroot with ⟨_, _, _, _, _, _, heq, _⟩
      exact absurd heq (Term.app_ne_esub _ _ _ _ _)
    · exact absurd ht₁ (WeakClosure.not_lam hno_lam _ _ _)
    · exact Or.inl ⟨u₁, rfl⟩
  · rcases (WeakClosure.esub_iff (fun π _ _ h ↦ h.perm π (fun _ _ ↦ trivial))
      (fun _ _ h ↦ h.fv_subset)).mp (stepWeakExp_iff.mp hstep) with
        hroot | ⟨_, ht₁, _⟩ | ⟨u₁, _, rfl⟩
    · have h0 : (0 : ℕ) ∈ (Term.mk ceV1).ofv :=
        (exists_rootExp_esub_iff (Term.mk ceV1) 0 u).mp ⟨m', hroot⟩
      simp [ceV1] at h0
    · rw [ceV1, Term.mk_lam] at ht₁
      exact absurd ht₁ (WeakClosure.not_lam hno_lam _ _ _)
    · exact Or.inr ⟨u₁, rfl⟩

private theorem ce_good_stepStredApp {m m' : Term ℕ}
    (hgood : CeGood m) (hstep : StepStredApp m m') : CeGood m' := by
  have hno_lam : ∀ (x : ℕ) (t r' : Term ℕ), ¬ RootStredApp (.lam x t) r' := by
    rintro x t r' h
    rcases rootStredApp_iff.mp h with ⟨_, _, c, _, _, heq, _⟩
    exact Term.lam_ne_app x t _ c heq
  rcases hgood with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · rcases WeakClosure.app_iff.mp (stepStredApp_iff.mp hstep) with
      hroot | ⟨_, ht₁, _⟩ | ⟨u₁, _, rfl⟩
    · rcases rootStredApp_iff.mp hroot with ⟨_, _, _, _, _, heq, _⟩
      exact absurd (Term.app_inj.mp heq).1 (Term.lam_ne_esub _ _ _ _ _)
    · exact absurd ht₁ (WeakClosure.not_lam hno_lam _ _ _)
    · exact Or.inl ⟨u₁, rfl⟩
  · rcases (WeakClosure.esub_iff (fun π _ _ h ↦ h.perm π) (fun _ _ h ↦ h.fv_subset)).mp
      (stepStredApp_iff.mp hstep) with hroot | ⟨_, ht₁, _⟩ | ⟨u₁, _, rfl⟩
    · rcases rootStredApp_iff.mp hroot with ⟨_, _, _, _, _, heq, _⟩
      exact absurd heq (Term.esub_ne_app _ _ _ _ _)
    · rw [ceV1, Term.mk_lam] at ht₁
      exact absurd ht₁ (WeakClosure.not_lam hno_lam _ _ _)
    · exact Or.inr ⟨u₁, rfl⟩

private def ceS0 : SillyMAMState ℕ := ⟨[], ceE0, [], []⟩

private def ceS10 : SillyMAMState ℕ := ⟨[(ceV4, 2), (ceV6, 3), (ceV1, 0)], ceV5, [], []⟩

private theorem ce_init : (sillyMAM (V := ℕ)).init (Term.mk ceE0) ceS0 := by
  refine (sillyMAM_init _ _).mpr (sillyMAMInit_iff.mpr ⟨ceE0, ?_, ?_, ?_, rfl, rfl⟩)
  · simp [ceE0, ceU0, ceV1, ceV4, ceV5]
  · simp [PreTerm.isClosed_iff, ceE0, ceU0, ceV1, ceV4, ceV5]
  · simp [PreTerm.wellBound_iff, ceE0, ceU0, ceV1, ceV4, ceV5]

private def ceRun : (sillyMAM (V := ℕ)).Run ceS0 ceS10 :=
  .cons ((sillyMAM_step _ _ _).mpr (SillyMAMStep.sea1 [] (.lam 0 ceV1) ceU0 [] [])) <|
  .cons ((sillyMAM_step _ _ _).mpr (SillyMAMStep.m [] 0 ceV1 ceU0 [] [])) <|
  .cons ((sillyMAM_step _ _ _).mpr
    (SillyMAMStep.sea2 [] ceV1 ((PreTerm.isValue_iff _).mpr ⟨1, .var 1, rfl⟩) 0 ceU0 [])) <|
  .cons ((sillyMAM_step _ _ _).mpr
    (SillyMAMStep.sea1 [(ceV1, 0)] (.lam 2 (.app (.lam 3 (.var 3)) ceV4)) ceV5 [] [])) <|
  .cons ((sillyMAM_step _ _ _).mpr
    (SillyMAMStep.m [(ceV1, 0)] 2 (.app (.lam 3 (.var 3)) ceV4) ceV5 [] [])) <|
  .cons ((sillyMAM_step _ _ _).mpr
    (SillyMAMStep.sea1 [(ceV1, 0)] (.lam 3 (.var 3)) ceV4 [] [(2, ceV5)])) <|
  .cons ((sillyMAM_step _ _ _).mpr
    (SillyMAMStep.m [(ceV1, 0)] 3 (.var 3) ceV4 [] [(2, ceV5)])) <|
  .cons ((sillyMAM_step _ _ _).mpr
    (SillyMAMStep.e [(ceV1, 0)] 3 ceV4 ceV6 [] [] [(2, ceV5)] ce_alpha_v4_v6
      (by simp [PreTerm.wellBound_iff, ceV6])
      (by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        simp only [ceV6, PreTerm.bv_lam, PreTerm.bv_var, Finset.mem_insert,
          Finset.notMem_empty, or_false] at hz1
        subst hz1
        simp [SillyMAMState.allVars_def, ceV1, ceV4, ceV5, PreTerm.allVars_apply] at hz2))) <|
  .cons ((sillyMAM_step _ _ _).mpr
    (SillyMAMStep.sea2 [(ceV1, 0)] ceV6 ((PreTerm.isValue_iff _).mpr ⟨6, .var 6, rfl⟩)
      3 ceV4 [(2, ceV5)])) <|
  .cons ((sillyMAM_step _ _ _).mpr
    (SillyMAMStep.sea2 [(ceV6, 3), (ceV1, 0)] ceV4
      ((PreTerm.isValue_iff _).mpr ⟨4, .var 4, rfl⟩) 2 ceV5 [])) <|
  .nil ceS10

private theorem ce_final : (sillyMAM (V := ℕ)).IsFinal ceS10 := by
  rw [AbstractMachine.isFinal_iff_not_step]
  intro _ _ hstep
  cases (sillyMAM_step _ _ _).mp hstep

/-- **Sharpness counterexample for non-transitive `Stred`**: on `V = ℕ`, there exists a closed
pure λ-term `t₀`, an initial state `s`, a final state `s'`, and a Silly MAM run `r` from `s` to
`s'` such that no `StepWeakNonGC`-reduct `m` of `t₀` satisfies single-step
`Stred m (decodeState s')`. Thus `StredStar` in `sillyMAM_runs_to_evals` and
`sillyMAM_evals_to_runs` is sharp. -/
theorem not_sillyMAM_runs_to_evals_single_stred :
    ∃ (t₀ : Term ℕ) (s s' : SillyMAMState ℕ) (_ : (sillyMAM (V := ℕ)).Run s s'),
      t₀.IsClosed ∧ t₀.isLambdaTerm ∧ (sillyMAM (V := ℕ)).init t₀ s ∧
        (sillyMAM (V := ℕ)).IsFinal s' ∧
      ∀ m : Term ℕ, Relation.ReflTransGen StepWeakNonGC t₀ m → ¬ Stred m (decodeState s') := by
  refine ⟨Term.mk ceE0, ceS0, ceS10, ceRun, ?_, ?_, ce_init, ce_final, ?_⟩
  · simp [ceE0, ceU0, ceV1, ceV4, ceV5]
  · simp [ceE0, ceU0, ceV1, ceV4, ceV5]
  · intro m hrtc hstred
    have hgood0 : CeGood (Term.mk ceE0) := Or.inl ⟨Term.mk ceU0, by simp [ceE0]⟩
    have hgood_m : CeGood m := by
      clear hstred
      induction hrtc with
      | refl => exact hgood0
      | tail _ hstep ih =>
        rcases stepWeakNonGC_iff.mp hstep with hm | he
        · exact ce_good_stepWeakMult ih hm
        · exact ce_good_stepWeakExp ih he
    rcases stred_iff.mp hstred with ⟨m₁, hstapp, hstans⟩
    have hgood_m₁ : CeGood m₁ := by
      have hrtc_app := stredApp_iff.mp hstapp
      clear hstapp hstans
      induction hrtc_app with
      | refl => exact hgood_m
      | tail _ hstep ih => exact ce_good_stepStredApp ih hstep
    have hdepth_m₁ : m₁.esubDepth ≤ 1 := by
      rcases hgood_m₁ with ⟨u, rfl⟩ | ⟨u, rfl⟩
      · simp [Term.esubDepth_app]
      · simp [Term.esubDepth_esub, Term.esubDepth_lam, ceV1]
    have hdepth_le : (decodeState ceS10).esubDepth ≤ 2 := by
      have h1 := StredAns.esubDepth_le hstans
      omega
    have hdepth_s10 : (decodeState ceS10).esubDepth = 3 := by
      simp [ceS10, decodeState_mk, Term.esubDepth_esub, Term.esubDepth_lam, ceV1]
    omega

/-- Positive witness of a nontrivial terminating Silly MAM run on `V = ℕ` exercising both
principal (`m`, `e`) and search (`sea1`, `sea2`) transitions and ending at an answer. -/
theorem exists_sillyMAM_final_run_witness :
    ∃ (t : Term ℕ) (s s' : SillyMAMState ℕ) (r : (sillyMAM (V := ℕ)).Run s s'),
      (sillyMAM (V := ℕ)).init t s ∧ (sillyMAM (V := ℕ)).IsFinal s' ∧
      0 < r.principalCount ∧ 0 < r.searchCount ∧ IsAnswer (decodeState s') := by
  refine ⟨Term.mk ceE0, ceS0, ceS10, ceRun, ce_init, ce_final, ?_, ?_, ?_⟩
  · simp [ceRun, AbstractMachine.Run.principalCount_cons, sillyMAM_isPrincipal]
  · simp [ceRun, AbstractMachine.Run.searchCount_cons, sillyMAM_isPrincipal]
  · have hreach := ceRun.isReachable_end (AbstractMachine.isReachable_of_init ce_init)
    rcases sillyMAM_halt hreach ce_final with ⟨_, _, _, hans⟩
    exact hans

/-- Negative witness of an ill-bound Silly MAM state on `V = ℕ` that is not reachable from any
initial state. -/
theorem exists_sillyMAM_not_reachable :
    ∃ s : SillyMAMState ℕ, ¬ (sillyMAM (V := ℕ)).IsReachable s := by
  refine ⟨⟨[], .app (.lam 0 (.var 0)) (.lam 0 (.var 0)), [], []⟩, fun hreach ↦ ?_⟩
  have hnodup := (sillyMAM_invariant_of_reachable hreach).nodup_allBinders
  simp [SillyMAMState.allBinders_def] at hnodup

end CounterexampleAndWitnesses

end LinearSubstitutionCalculus
