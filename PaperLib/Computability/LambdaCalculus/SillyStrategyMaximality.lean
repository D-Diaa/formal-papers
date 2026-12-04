/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.LambdaCalculus.SillyStrategy

import PaperLib.Computability.LambdaCalculus.SillyStrategyPostponement
import PaperLib.Computability.LambdaCalculus.TightMultiTypes

/-!
# Normalization and Maximality of the Call-by-Silly Strategy

This module establishes that on closed terms of the weak linear substitution calculus, the
call-by-silly strategy (`LinearSubstitutionCalculus.StepCbS`) is both normalizing and maximal
(longest) among all weak silly substitution calculus (`LinearSubstitutionCalculus.StepWeakSSC`)
evaluations to strict answers, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main results

* `LinearSubstitutionCalculus.exists_relPow_stepCbS_of_relPow_stepWeakSSC`: whenever a closed term
  `t` reduces under `StepWeakSSC` in `h` steps to a strict answer `s`, `t` also reduces to `s`
  under `StepCbS` in some finite number `k` of steps.
* `LinearSubstitutionCalculus.le_length_of_relPow_stepCbS_of_relPow_stepWeakSSC`: whenever a closed
  term `t` reduces to a strict answer `s` in `h` `StepWeakSSC` steps and `k` `StepCbS` steps,
  `h ≤ k`.
* `LinearSubstitutionCalculus.cbs_normalizing_and_maximal`: combined normalization and length
  maximality of `StepCbS` over all weak evaluations to `s`.
* `LinearSubstitutionCalculus.exists_cbs_maximal_witness`: concrete closed terms on `V = ℕ`
  witnessing both equality (`h = k = 3`) and strict inequality (`h = 3 < 4 = k`).

## References

* H. P. Barendregt, *The Lambda Calculus: Its Syntax and Semantics*, rev. ed., Studies in Logic
  and the Foundations of Mathematics 103, North-Holland Publishing Co., Amsterdam, 1984, Ch. 3
  and Ch. 13, ISBN 0-444-87508-5.

## Tags

lambda calculus, linear substitution calculus, call-by-silly, normalization, maximal strategy
-/

public section

namespace LinearSubstitutionCalculus

universe u

section Maximality

open MultiTypes

variable {V : Type u} [DecidableEq V] [Infinite V]

private theorem relPow_stepWeakSSC_to_weakSSCSeq {h : ℕ} {t s : Term V}
    (hred : Relation.RelPow StepWeakSSC h t s) :
    ∃ d : WeakSSCSeq t s, d.length = h := by
  induction hred with
  | zero a => exact ⟨.nil a, by simp⟩
  | succ hab _ ih =>
    rcases ih with ⟨d, rfl⟩
    rcases stepWeakSSC_iff_exists_labeled.mp hab with ⟨l, hl⟩
    exact ⟨.cons hl d, by simp⟩

private theorem relPow_stepWeakNonGC_to_weakSSCSeq {n : ℕ} {t m : Term V}
    (hred : Relation.RelPow StepWeakNonGC n t m) :
    ∃ d : WeakSSCSeq t m, d.countLabel (fun l ↦ l ≠ .gcv) = n := by
  induction hred with
  | zero a => exact ⟨.nil a, by simp⟩
  | succ hab _ ih =>
    rcases ih with ⟨d, hd⟩
    rcases stepWeakNonGC_iff.mp hab with hm | he
    · refine ⟨.cons (l := .mult) ((stepWeakSSCLabeled_mult _ _).mpr hm) d, ?_⟩
      simp only [ne_eq, Relation.LabeledSeq.countLabel_cons, reduceCtorEq, not_false_eq_true,
        ↓reduceIte, hd]
      omega
    · refine ⟨.cons (l := .exp) ((stepWeakSSCLabeled_exp _ _).mpr he) d, ?_⟩
      simp only [ne_eq, Relation.LabeledSeq.countLabel_cons, reduceCtorEq, not_false_eq_true,
        ↓reduceIte, hd]
      omega

private theorem cbSSeq_to_relPow_stepCbS {t s : Term V} (seq : CbSSeq t s) :
    Relation.RelPow StepCbS seq.length t s :=
  seq.toRelPow.mono fun _ _ h ↦ stepCbS_iff_exists_labeled.mpr h

private theorem relPow_stepWeakNonGC_isClosed {n : ℕ} {t m : Term V}
    (ht : t.IsClosed) (hred : Relation.RelPow StepWeakNonGC n t m) : m.IsClosed := by
  induction hred with
  | zero _ => exact ht
  | succ hab _ ih => exact ih (hab.isClosed ht)

private theorem isNormalForm_stepWeakNonGC_of_isNormalForm_stepWeakSSC {s : Term V}
    (hnf : Relation.IsNormalForm StepWeakSSC s) :
    Relation.IsNormalForm StepWeakNonGC s := fun s' h ↦
  hnf s' ((stepWeakNonGC_iff.mp h).elim
    (fun hm ↦ stepWeakSSC_iff.mpr (Or.inl hm))
    (fun he ↦ stepWeakSSC_iff.mpr (Or.inr (Or.inl he))))

private theorem isNormalForm_stepWeakGCVal_of_isNormalForm_stepWeakSSC {s : Term V}
    (hnf : Relation.IsNormalForm StepWeakSSC s) :
    Relation.IsNormalForm StepWeakGCVal s := fun s' h ↦
  hnf s' (stepWeakSSC_iff.mpr (Or.inr (Or.inr h)))

private theorem relPow_stepCbSNonGC_eq_add_of_tight {k m e : ℕ} {Γ : TypeCtx V} {t a : Term V}
    (d : SillyMultiDerivation m e Γ t (.linear .norm))
    (hred : Relation.RelPow StepCbSNonGC k t a) (ha : IsAnswer a) :
    k = m + e := by
  induction hred generalizing m e with
  | zero _ =>
    rcases SillyMultiDerivation.tight_of_isAnswer ha d with ⟨_, rfl, rfl⟩
    rfl
  | succ hab _ ih =>
    rcases stepCbSNonGC_iff.mp hab with hm | he
    · rcases SillyMultiDerivation.silly_subject_reduction_mult d hm with ⟨hm1, hd'⟩
      obtain ⟨d'⟩ := hasSillyMultiType_iff.mp hd'
      have hrec := ih d' ha
      omega
    · rcases SillyMultiDerivation.silly_subject_reduction_exp d he with ⟨he1, hd'⟩
      obtain ⟨d'⟩ := hasSillyMultiType_iff.mp hd'
      have hrec := ih d' ha
      omega

private theorem relPow_stepWeakNonGC_le_add_of_derivation {h₁ m e : ℕ} {Γ : TypeCtx V}
    {t m₁ : Term V} {L : LinearType}
    (d : SillyMultiDerivation m e Γ t (.linear L))
    (hred : Relation.RelPow StepWeakNonGC h₁ t m₁) :
    h₁ ≤ m + e := by
  rcases relPow_stepWeakNonGC_to_weakSSCSeq hred with ⟨dseq, rfl⟩
  exact SillyMultiDerivation.weak_correctness_non_gcv d dseq

/-- **Normalization of Call-by-Silly on Closed Terms**: if a closed term `t` reduces under
`StepWeakSSC` in `h` steps to a strict answer `s`, then `t` reduces under `StepCbS` to `s` in
some finite number `k` of steps. -/
theorem exists_relPow_stepCbS_of_relPow_stepWeakSSC {h : ℕ} {t s : Term V}
    (ht : t.IsClosed) (hs : IsStrictAnswer s)
    (hred : Relation.RelPow StepWeakSSC h t s) :
    ∃ k : ℕ, Relation.RelPow StepCbS k t s := by
  rcases SillyMultiDerivation.weak_completeness hred.reflTransGen hs.isWeakNormal with ⟨Γ, htyp⟩
  rcases typable_iff.mp htyp with ⟨m, e, ⟨d⟩⟩
  have hΓ : Γ = 0 := d.eq_zero_of_isClosed ht
  subst hΓ
  rcases d.tight_correctness ht with ⟨sa, seq, _, _, hnf_sa, _, _⟩
  have hcbs : Relation.RelPow StepCbS seq.length t sa := cbSSeq_to_relPow_stepCbS seq
  have hweak_sa : Relation.ReflTransGen StepWeakSSC t sa :=
    (hcbs.mono fun _ _ step ↦ step.stepWeakSSC).reflTransGen
  have heq : sa = s := Relation.normalForm_unique_of_isConfluent isConfluent_stepWeakSSC
    ⟨hweak_sa, hnf_sa⟩ ⟨hred.reflTransGen, hs.isNormalForm_stepWeakSSC⟩
  exact ⟨seq.length, heq ▸ hcbs⟩

/-- **Maximality of Call-by-Silly on Closed Terms**: every `StepWeakSSC` reduction of length `h`
from a closed term `t` to a strict answer `s` is at most as long as any `StepCbS` reduction of
length `k` from `t` to `s`. -/
theorem le_length_of_relPow_stepCbS_of_relPow_stepWeakSSC {h k : ℕ} {t s : Term V}
    (ht : t.IsClosed) (hs : IsStrictAnswer s)
    (hweak : Relation.RelPow StepWeakSSC h t s)
    (hcbs : Relation.RelPow StepCbS k t s) :
    h ≤ k := by
  -- Step 1: Postpone weak garbage collection to obtain intermediate term `m₁` and counts.
  rcases relPow_stepWeakSSC_to_weakSSCSeq hweak with ⟨d, hd_len⟩
  rcases gc_postponement_weak d with ⟨m₁, h₂, hgc_le, hngc₁, hgc₁⟩
  have hpart : d.countLabel (· = .gcv) + d.countLabel (fun l ↦ l ≠ .gcv) = h := by
    rw [← hd_len]
    exact d.countLabel_add_countLabel_not (· = .gcv)
  -- Step 2: Postpone call-by-silly garbage collection to split `k = k₁ + k₂` at `m₂`.
  rcases gc_postponement_cbs_relPow hcbs with ⟨k₁, k₂, m₂, hk, hngc₂_cbs, hgc₂_cbs⟩
  have hngc₂ : Relation.RelPow StepWeakNonGC k₁ t m₂ :=
    hngc₂_cbs.mono fun _ _ step ↦ step.stepWeakNonGC
  have hgc₂ : Relation.RelPow StepWeakGCVal k₂ m₂ s :=
    hgc₂_cbs.mono fun _ _ step ↦ step.stepWeakGCVal
  -- Step 3: Non-erasing normal forms uniquely identify `m₁ = m₂`, and diamond yields `h₂ = k₂`.
  have hnf_s : Relation.IsNormalForm StepWeakSSC s := hs.isNormalForm_stepWeakSSC
  have hnf_s_ngc : Relation.IsNormalForm StepWeakNonGC s :=
    isNormalForm_stepWeakNonGC_of_isNormalForm_stepWeakSSC hnf_s
  have hnf_s_gcv : Relation.IsNormalForm StepWeakGCVal s :=
    isNormalForm_stepWeakGCVal_of_isNormalForm_stepWeakSSC hnf_s
  have hnf_m₁ : Relation.IsNormalForm StepWeakNonGC m₁ :=
    isNormalForm_stepWeakNonGC_of_relPow_stepWeakGCVal hgc₁ hnf_s_ngc
  have hnf_m₂ : Relation.IsNormalForm StepWeakNonGC m₂ :=
    isNormalForm_stepWeakNonGC_of_relPow_stepWeakGCVal hgc₂ hnf_s_ngc
  have hm_eq : m₁ = m₂ := Relation.normalForm_unique_of_isConfluent isConfluent_stepWeakNonGC
    ⟨hngc₁.reflTransGen, hnf_m₁⟩ ⟨hngc₂.reflTransGen, hnf_m₂⟩
  have hh₂_eq_k₂ : h₂ = k₂ :=
    isDiamond_stepWeakGCVal.length_eq_of_isNormalForm (hm_eq ▸ hgc₁) hgc₂ hnf_s_gcv
  -- Step 4: Quantitative completeness gives `h₁ ≤ m + e = k₁`, whence `h ≤ k`.
  rcases SillyMultiDerivation.weak_completeness hweak.reflTransGen hs.isWeakNormal with ⟨Γ, htyp⟩
  rcases typable_iff.mp htyp with ⟨m, e, ⟨d_ty⟩⟩
  have hΓ : Γ = 0 := d_ty.eq_zero_of_isClosed ht
  subst hΓ
  have hh₁_le : d.countLabel (fun l ↦ l ≠ .gcv) ≤ m + e :=
    relPow_stepWeakNonGC_le_add_of_derivation d_ty hngc₁
  have hm₂_cl : m₂.IsClosed := relPow_stepWeakNonGC_isClosed ht hngc₂
  have hm₂_ofv : m₂.ofv = ∅ :=
    Finset.subset_empty.mp (m₂.ofv_subset_fv.trans (by rw [(Term.isClosed_iff _).mp hm₂_cl]))
  have hm₂_ans : IsAnswer m₂ := (isNormalForm_stepWeakNonGC_iff_isAnswer hm₂_ofv).mp hnf_m₂
  have hk₁_eq : k₁ = m + e := relPow_stepCbSNonGC_eq_add_of_tight d_ty hngc₂_cbs hm₂_ans
  omega

/-- **Normalization and Maximality of Call-by-Silly**: if a closed term `t` reduces under
`StepWeakSSC` in `h` steps to a strict answer `s`, then `t` reduces under `StepCbS` to `s` in
some `k ≥ h` steps, and every `StepCbS` reduction from `t` to `s` has length at least `h`. -/
theorem cbs_normalizing_and_maximal {h : ℕ} {t s : Term V}
    (ht : t.IsClosed) (hs : IsStrictAnswer s)
    (hweak : Relation.RelPow StepWeakSSC h t s) :
    (∃ k : ℕ, Relation.RelPow StepCbS k t s ∧ h ≤ k) ∧
      ∀ k : ℕ, Relation.RelPow StepCbS k t s → h ≤ k := by
  rcases exists_relPow_stepCbS_of_relPow_stepWeakSSC ht hs hweak with ⟨k, hk⟩
  exact ⟨⟨k, hk, le_length_of_relPow_stepCbS_of_relPow_stepWeakSSC ht hs hweak hk⟩,
    fun k' hk' ↦ le_length_of_relPow_stepCbS_of_relPow_stepWeakSSC ht hs hweak hk'⟩

end Maximality

/-! ## Non-Vacuity and Strict Separation Witnesses on `V = ℕ` -/

private theorem stepCbS_of_mult {t t' : Term ℕ} (h : StepCbSMult t t') : StepCbS t t' :=
  stepCbS_iff.mpr (Or.inl h)

private theorem stepCbS_of_eyn {t t' : Term ℕ} (h : StepCbSEyn t t') : StepCbS t t' :=
  stepCbS_iff.mpr (Or.inr (Or.inr (Or.inl h)))

private theorem stepCbS_of_gcv {t t' : Term ℕ} (h : StepCbSGCVal t t') : StepCbS t t' :=
  stepCbS_iff.mpr (Or.inr (Or.inr (Or.inr h)))

/-- Non-degenerate positive witnesses on `V = ℕ`:
1. The closed term `t₁ = (λ0. 0) (λ1. 1)` evaluates to the strict answer `s = λ1. 1` in
   `3` steps under both `StepWeakSSC` and `StepCbS` (`h = k = 3`).
2. The closed term `t₂ = 0[0 ← (λ1. 1)[3 ← λ2. 2]]` evaluates to the strict answer `s = λ1. 1` in
   `3` `StepWeakSSC` steps and `4` `StepCbS` steps, exhibiting strict maximality (`3 < 4`). -/
theorem exists_cbs_maximal_witness :
    let id₁ : Term ℕ := .lam 1 (.var 1)
    let id₂ : Term ℕ := .lam 2 (.var 2)
    let t₁ : Term ℕ := .app (.lam 0 (.var 0)) id₁
    let t₂ : Term ℕ := .esub (.var 0) 0 (.esub id₁ 3 id₂)
    t₁.IsClosed ∧ t₂.IsClosed ∧ IsStrictAnswer id₁ ∧
      Relation.RelPow StepWeakSSC 3 t₁ id₁ ∧ Relation.RelPow StepCbS 3 t₁ id₁ ∧
      Relation.RelPow StepWeakSSC 3 t₂ id₁ ∧ Relation.RelPow StepCbS 4 t₂ id₁ := by
  dsimp only
  let id₁ : Term ℕ := .lam 1 (.var 1)
  let id₂ : Term ℕ := .lam 2 (.var 2)
  let u : Term ℕ := .esub id₁ 3 id₂
  have hid₁_val : id₁.IsValue := (Term.isValue_iff _).mpr ⟨1, .var 1, rfl⟩
  have hid₂_val : id₂.IsValue := (Term.isValue_iff _).mpr ⟨2, .var 2, rfl⟩
  have hid₁_sa : IsStrictAnswer id₁ := .val hid₁_val
  have hid₁_ans : IsAnswer id₁ := .val hid₁_val
  have ht₁_cl : (Term.app (.lam (0 : ℕ) (.var 0)) id₁).IsClosed := by
    rw [Term.isClosed_iff]; simp [id₁]
  have ht₂_cl : (Term.esub (.var (0 : ℕ)) 0 u).IsClosed := by
    rw [Term.isClosed_iff]; simp [u, id₁, id₂]
  -- Step 1: Tight equality witness `t₁ →³ id₁` under both `StepCbS` and `StepWeakSSC`.
  have hm₁ : StepCbSMult (.app (.lam (0 : ℕ) (.var 0)) id₁) (.esub (.var 0) 0 id₁) :=
    StepCbSMult.of_root (rootMult_iff.mpr ⟨.hole, 0, .var 0, id₁, by simp, by simp, by simp⟩)
  have he₁ : StepCbSEyn (.esub (.var (0 : ℕ)) 0 id₁) (.esub id₁ 0 id₁) :=
    StepCbSEyn.of_root (rootExp_iff.mpr ⟨NameCtx.hole.toWeakCtx, 0, id₁,
      isNameWeakCtx_toWeakCtx .hole, by simp, by simp [id₁], by simp, by simp⟩)
  have hg₁ : StepCbSGCVal (.esub id₁ (0 : ℕ) id₁) id₁ :=
    StepCbSGCVal.of_root (rootGCVal_iff.mpr ⟨.hole, id₁, id₁, 0, hid₁_val, by simp [id₁],
      by simp, by simp, by simp⟩)
  have hcbs₁ : Relation.RelPow StepCbS 3 (.app (.lam (0 : ℕ) (.var 0)) id₁) id₁ :=
    .succ (stepCbS_of_mult hm₁) (.succ (stepCbS_of_eyn he₁) (.single (stepCbS_of_gcv hg₁)))
  have hweak₁ : Relation.RelPow StepWeakSSC 3 (.app (.lam (0 : ℕ) (.var 0)) id₁) id₁ :=
    hcbs₁.mono fun _ _ h ↦ h.stepWeakSSC
  -- Step 2: Strict separation witness `t₂ →³ id₁` weakly vs `t₂ →⁴ id₁` under `StepCbS`.
  have hu_gcv_root : RootGCVal u id₁ :=
    rootGCVal_iff.mpr ⟨.hole, id₁, id₂, 3, hid₂_val, by simp [id₁], by simp, by simp [u], by simp⟩
  have hweak₂_1 : StepWeakSSC (.esub (.var (0 : ℕ)) 0 u) (.esub (.var 0) 0 id₁) :=
    stepWeakSSC_iff.mpr (Or.inr (Or.inr (stepWeakGCVal_iff.mpr
      (WeakClosure.esubR (.var 0) 0 (WeakClosure.of_root hu_gcv_root)))))
  have hweak₂_2 : StepWeakSSC (.esub (.var (0 : ℕ)) 0 id₁) (.esub id₁ 0 id₁) :=
    (stepCbS_of_eyn he₁).stepWeakSSC
  have hweak₂_3 : StepWeakSSC (.esub id₁ (0 : ℕ) id₁) id₁ :=
    (stepCbS_of_gcv hg₁).stepWeakSSC
  have hweak₂ : Relation.RelPow StepWeakSSC 3 (.esub (.var (0 : ℕ)) 0 u) id₁ :=
    .succ hweak₂_1 (.succ hweak₂_2 (.single hweak₂_3))
  have hcbs₂_1 : StepCbSEyn (.esub (.var (0 : ℕ)) 0 u) (.esub u 0 u) :=
    StepCbSEyn.of_root (rootExp_iff.mpr ⟨NameCtx.hole.toWeakCtx, 0, u,
      isNameWeakCtx_toWeakCtx .hole, by simp, by simp [u, id₁, id₂], by simp, by simp⟩)
  have hcbs₂_2 : StepCbSGCVal (.esub u (0 : ℕ) u) (.esub id₁ 0 u) := by
    simpa [AuxCtx.plug_esubL] using
      (StepCbSGCVal.of_root hu_gcv_root).aux_plug (.esubL .hole 0 u)
  have hcbs₂_3 : StepCbSGCVal (.esub id₁ (0 : ℕ) u) (.esub id₁ 0 id₁) := by
    simpa [AuxCtx.plug_ansEsub] using
      (StepCbSGCVal.of_root hu_gcv_root).aux_plug (.ansEsub id₁ hid₁_ans 0 .hole)
  have hcbs₂ : Relation.RelPow StepCbS 4 (.esub (.var (0 : ℕ)) 0 u) id₁ :=
    .succ (stepCbS_of_eyn hcbs₂_1)
      (.succ (stepCbS_of_gcv hcbs₂_2)
        (.succ (stepCbS_of_gcv hcbs₂_3) (.single (stepCbS_of_gcv hg₁))))
  exact ⟨ht₁_cl, ht₂_cl, hid₁_sa, hweak₁, hcbs₁, hweak₂, hcbs₂⟩

end LinearSubstitutionCalculus
