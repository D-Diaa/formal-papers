module

public import PaperLib.Computability.Complexity.RatPoly.Polynomial

import Mathlib.Tactic.FinCases

import all PaperLib.Computability.Complexity.PolynomialTime.Defs
import all PaperLib.Computability.Complexity.PolynomialTime.Basic
import all PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Pseudo-Polynomial-Time Computability and Polynomial-Magnitude Collapse

This module formalizes deterministic pseudo-polynomial-time computability
(`Computability.ComputableInPseudoPolyTime`) over `Turing.FinTM2`, the maximum coefficient
magnitude `Computability.ratPolyMaxNumericValue` on `Computability.RatPolyOfDegreeLE`, the
polynomial-magnitude collapse theorem (`Computability.ComputableInPseudoPolyTime.comp_poly_val`),
and an unconditional strict separation between pseudo-polynomial time and polynomial time on binary
integers (`Computability.exists_computableInPseudoPolyTime_not_computableInPolyTime`).

## Main declarations

- `Computability.ComputableInPseudoPolyTime`,
  `Computability.ComputableInPolyTime.computableInPseudoPolyTime`,
  `Computability.ComputableInPseudoPolyTime.of_eq`,
  `Computability.ComputableInPseudoPolyTime.mono_val`.
- `Computability.ratPolyMaxNumericValue`, `Computability.ratPolyMaxNumericValue_le_iff`,
  `Computability.ratPolyMaxNumericValue_const_pow_two`.
- `Computability.ComputableInPseudoPolyTime.comp_poly_val`.
- `Computability.computableInPseudoPolyTime_replicate_encodeBinaryNat`,
  `Computability.not_computableInPolyTime_replicate_encodeBinaryNat`,
  `Computability.exists_computableInPseudoPolyTime_not_computableInPolyTime`.
-/

@[expose] public section

namespace Computability

/-! ### Section 1: Pseudo-Polynomial Time and Polynomial-Magnitude Collapse -/

/-- Deterministic pseudo-polynomial-time computability relative to input encoding `ea`,
numeric magnitude `val : α → ℕ`, and output encoding `eb`. -/
def ComputableInPseudoPolyTime {α β αΓ βΓ : Type} (ea : α → List αΓ) (val : α → ℕ)
    (eb : β → List βΓ) (f : α → β) : Prop :=
  ∃ (M : Turing.TM2ComputableAux αΓ βΓ) (p : Polynomial ℕ),
    ∀ a : α, Nonempty (Turing.TM2OutputsInTime M.tm ((ea a).map M.inputAlphabet.invFun)
      (some ((eb (f a)).map M.outputAlphabet.invFun)) (p.eval ((ea a).length + val a)))

/-- Definitional equality for `ComputableInPseudoPolyTime`. -/
lemma computableInPseudoPolyTime_def {α β αΓ βΓ : Type} (ea : α → List αΓ) (val : α → ℕ)
    (eb : β → List βΓ) (f : α → β) :
    ComputableInPseudoPolyTime ea val eb f =
      ∃ (M : Turing.TM2ComputableAux αΓ βΓ) (p : Polynomial ℕ),
        ∀ a : α, Nonempty (Turing.TM2OutputsInTime M.tm ((ea a).map M.inputAlphabet.invFun)
          (some ((eb (f a)).map M.outputAlphabet.invFun)) (p.eval ((ea a).length + val a))) := rfl

@[simp, grind =] lemma computableInPseudoPolyTime_iff {α β αΓ βΓ : Type} (ea : α → List αΓ)
    (val : α → ℕ) (eb : β → List βΓ) (f : α → β) :
    ComputableInPseudoPolyTime ea val eb f ↔
      ∃ (M : Turing.TM2ComputableAux αΓ βΓ) (p : Polynomial ℕ),
        ∀ a : α, Nonempty (Turing.TM2OutputsInTime M.tm ((ea a).map M.inputAlphabet.invFun)
          (some ((eb (f a)).map M.outputAlphabet.invFun))
            (p.eval ((ea a).length + val a))) := Iff.rfl

/-- Every polynomial-time computable map is pseudo-polynomial-time computable with respect to
every numeric magnitude `val`. -/
theorem ComputableInPolyTime.computableInPseudoPolyTime {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (hf : ComputableInPolyTime ea eb f) (val : α → ℕ) :
    ComputableInPseudoPolyTime ea val eb f := by
  rcases computableInPolyTime_iff.mp hf with ⟨M⟩
  exact ⟨M.toTM2ComputableAux, M.time, fun a ↦
    ⟨(M.outputsFun a).mono (M.time.monotone_eval_nat (Nat.le_add_right _ _))⟩⟩

/-- Pointwise equality transport for `ComputableInPseudoPolyTime`. -/
theorem ComputableInPseudoPolyTime.of_eq {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {val : α → ℕ} {eb : β → List βΓ} {f g : α → β}
    (hf : ComputableInPseudoPolyTime ea val eb f) (heq : ∀ a, f a = g a) :
    ComputableInPseudoPolyTime ea val eb g := by
  rcases hf with ⟨M, p, hp⟩; exact ⟨M, p, fun a ↦ by rw [← heq a]; exact hp a⟩

/-- Monotonicity of `ComputableInPseudoPolyTime` in the numeric magnitude `val`. -/
theorem ComputableInPseudoPolyTime.mono_val {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {val₁ val₂ : α → ℕ} {eb : β → List βΓ} {f : α → β}
    (hf : ComputableInPseudoPolyTime ea val₁ eb f) (hval : ∀ a, val₁ a ≤ val₂ a) :
    ComputableInPseudoPolyTime ea val₂ eb f := by
  rcases hf with ⟨M, p, hp⟩
  exact ⟨M, p, fun a ↦
    let ⟨h⟩ := hp a
    ⟨h.mono (p.monotone_eval_nat (Nat.add_le_add_left (hval a) _))⟩⟩

/-- Maximum numeric magnitude among all nonzero rational coefficients of `P : RatPolyOfDegreeLE d`
(`max |num| den` over nonzero terms, and `0` for the zero polynomial). -/
noncomputable def ratPolyMaxNumericValue {d : ℕ} (P : RatPolyOfDegreeLE d) : ℕ :=
  ((monomialsOfDegreeLE P.1 d).map fun s ↦
    max (P.2.1.coeff s).num.natAbs
      (if P.2.1.coeff s = 0 then 0 else (P.2.1.coeff s).den)).foldr max 0

/-- Definitional equality for `ratPolyMaxNumericValue`. -/
lemma ratPolyMaxNumericValue_def {d : ℕ} (P : RatPolyOfDegreeLE d) : ratPolyMaxNumericValue P =
    ((monomialsOfDegreeLE P.1 d).map fun s ↦
      max (P.2.1.coeff s).num.natAbs
        (if P.2.1.coeff s = 0 then 0 else (P.2.1.coeff s).den)).foldr max 0 := rfl

private lemma foldr_max_zero_le_iff (xs : List ℕ) (B : ℕ) :
    xs.foldr max 0 ≤ B ↔ ∀ x ∈ xs, x ≤ B := by
  induction xs with | nil => simp | cons _ _ ih => simp [Nat.max_le, ih]

@[simp, grind =] lemma ratPolyMaxNumericValue_zero (d n : ℕ) :
    ratPolyMaxNumericValue (⟨n, ⟨0, by simp⟩⟩ : RatPolyOfDegreeLE d) = 0 := by
  apply Nat.eq_zero_of_le_zero; rw [ratPolyMaxNumericValue_def, foldr_max_zero_le_iff]
  intro x hx; rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; simp

/-- Exact bound characterization for `ratPolyMaxNumericValue P`. -/
theorem ratPolyMaxNumericValue_le_iff {d : ℕ} (P : RatPolyOfDegreeLE d) (B : ℕ) :
    ratPolyMaxNumericValue P ≤ B ↔
      ∀ s : Fin P.1 →₀ ℕ, P.2.1.coeff s ≠ 0 →
        (P.2.1.coeff s).num.natAbs ≤ B ∧ (P.2.1.coeff s).den ≤ B := by
  rw [ratPolyMaxNumericValue_def, foldr_max_zero_le_iff]
  refine ⟨fun h s hs ↦ ?_, fun h x hx ↦ ?_⟩
  · simpa [hs, Nat.max_le] using h _ (List.mem_map_of_mem
      (mem_monomialsOfDegreeLE_of_mem_support P.2.2 (MvPolynomial.mem_support_iff.mpr hs)))
  · rcases List.mem_map.mp hx with ⟨s, _, rfl⟩
    by_cases hs : P.2.1.coeff s = 0 <;> simp [hs, Nat.max_le, h s]

private noncomputable def compPseudoProg {α₀ α α₀Γ αΓ βΓ : Type} {e₀ : α₀ → List α₀Γ}
    {ea : α → List αΓ} {g : α₀ → α}
    (h₁ : Turing.TM2ComputableInPolyTime e₀ ea g)
    (h₂ : Turing.TM2ComputableAux αΓ βΓ) :
    Turing.CompΛ h₁.tm.Λ h₂.tm.Λ →
      Turing.TM2.Stmt (Turing.compΓ h₁.tm.Γ h₂.tm.Γ αΓ) (Turing.CompΛ h₁.tm.Λ h₂.tm.Λ)
        (h₁.tm.σ × h₂.tm.σ × Option αΓ × Option (h₂.tm.Γ h₂.tm.k₀))
  | .inl (.inl l) =>
    Turing.liftStmt (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inl) (some (.inr false))
      (fun s ↦ s.1) (fun s v ↦ (v, s.2)) (h₁.tm.m l)
  | .inr false =>
    Turing.transferStmt (Sum.inl (Sum.inl h₁.tm.k₁)) (.inr ()) h₁.outputAlphabet
      (fun s ↦ s.2.2.1) (fun o ↦ (h₁.tm.initialState, h₂.tm.initialState, o, none))
      (h₁.tm.initialState, h₂.tm.initialState, none, none) (.inr false)
      (some (.inr true)) (Turing.sampleOpt αΓ)
  | .inr true =>
    Turing.transferStmt (.inr ()) (Sum.inl (Sum.inr h₂.tm.k₀)) h₂.inputAlphabet.symm
      (fun s ↦ s.2.2.2) (fun o ↦ (h₁.tm.initialState, h₂.tm.initialState, none, o))
      (h₁.tm.initialState, h₂.tm.initialState, none, none) (.inr true)
      (some (Sum.inl (Sum.inr h₂.tm.main))) (Turing.sampleOpt (h₂.tm.Γ h₂.tm.k₀))
  | .inl (.inr l) =>
    Turing.liftStmt (Sum.inl ∘ Sum.inr) (Sum.inl ∘ Sum.inr) none
      (fun s ↦ s.2.1) (fun s v ↦ (s.1, v, s.2.2)) (h₂.tm.m l)

private lemma compPseudoProg_phase1 {α₀ α α₀Γ αΓ βΓ : Type} {e₀ : α₀ → List α₀Γ}
    {ea : α → List αΓ} {g : α₀ → α}
    (h₁ : Turing.TM2ComputableInPolyTime e₀ ea g)
    (h₂ : Turing.TM2ComputableAux αΓ βΓ) (x : α₀) :
    let Γ' := Turing.compΓ h₁.tm.Γ h₂.tm.Γ αΓ
    let prog := compPseudoProg h₁ h₂
    let emptyStk : ∀ k', List (Γ' k') := fun _ ↦ []
    let mkStk₁ : (∀ k, List (h₁.tm.Γ k)) → ∀ k', List (Γ' k') :=
      fun S ↦ fun | .inl (.inl k) => S k | .inl (.inr _) | .inr () => []
    let mid := ea (g x)
    ∃ s ≤ h₁.time.eval (e₀ x).length + (mid.length + 1),
      (flip bind (Turing.TM2.step prog))^[s]
        (some (Turing.liftCfg (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inl) (some (.inr false))
          (fun v ↦ (v, h₂.tm.initialState, none, none)) mkStk₁
          (Turing.initList h₁.tm ((e₀ x).map h₁.inputAlphabet.invFun)))) =
        some ⟨some (.inr true), (h₁.tm.initialState, h₂.tm.initialState, none, none),
          Function.update (Function.update emptyStk (.inr ()) mid.reverse)
            (Sum.inl (Sum.inr h₂.tm.k₀)) []⟩ := by
  let _ := h₁.tm.kDecidableEq; let _ := h₂.tm.kDecidableEq
  let _ := h₂.tm.Γk₀Fin; let _ : Fintype αΓ := Fintype.ofEquiv _ h₂.inputAlphabet
  let K' := Turing.CompK h₁.tm.K h₂.tm.K; let Γ' := Turing.compΓ h₁.tm.Γ h₂.tm.Γ αΓ
  let v₀ := (h₁.tm.initialState, h₂.tm.initialState, (none : Option αΓ),
    (none : Option (h₂.tm.Γ h₂.tm.k₀)))
  let injK₁ : h₁.tm.K → K' := Sum.inl ∘ Sum.inl; let injK₂ : h₂.tm.K → K' := Sum.inl ∘ Sum.inr
  let injΛ₁ : h₁.tm.Λ → Turing.CompΛ h₁.tm.Λ h₂.tm.Λ := Sum.inl ∘ Sum.inl
  let prog := compPseudoProg h₁ h₂
  let mid := ea (g x); let out₁ := mid.map h₁.outputAlphabet.invFun
  let mkStk₁ : (∀ k, List (h₁.tm.Γ k)) → ∀ k', List (Γ' k') :=
    fun S ↦ fun | .inl (.inl k) => S k | .inl (.inr _) | .inr () => []
  let emptyStk : ∀ k', List (Γ' k') := fun _ ↦ []
  let init₁ : Turing.TM2.Cfg h₁.tm.Γ h₁.tm.Λ h₁.tm.σ :=
    Turing.initList h₁.tm ((e₀ x).map h₁.inputAlphabet.invFun)
  let halt₁ : Turing.TM2.Cfg h₁.tm.Γ h₁.tm.Λ h₁.tm.σ := Turing.haltList h₁.tm out₁
  have hout₁ := h₁.outputsFun x
  have hp₁ : ∃ s ≤ h₁.time.eval (e₀ x).length,
      (flip bind (Turing.TM2.step prog))^[s]
        (some (Turing.liftCfg injK₁ injΛ₁ (some (.inr false))
          (fun v ↦ (v, h₂.tm.initialState, none, none)) mkStk₁ init₁)) =
        some (Turing.liftCfg injK₁ injΛ₁ (some (.inr false))
          (fun v ↦ (v, h₂.tm.initialState, none, none)) mkStk₁ halt₁) :=
    ⟨hout₁.steps, hout₁.steps_le_m, Turing.iterate_liftStmt injK₁ injΛ₁ (some (.inr false))
      (fun s ↦ s.1) (fun s v ↦ (v, s.2)) (fun v ↦ (v, h₂.tm.initialState, none, none))
      (fun _ ↦ rfl) (fun _ _ ↦ rfl) mkStk₁ (fun _ _ ↦ rfl)
      (fun S k u ↦ by
        funext j; rcases j with ((k' | _) | ⟨⟩)
        · by_cases hk : k' = k
          · subst hk; simp [mkStk₁, injK₁]
          · rw [Function.update_of_ne (a := Sum.inl (Sum.inl k')) (a' := injK₁ k)
              (fun h ↦ hk (Sum.inl.inj (Sum.inl.inj h)))]; simp [mkStk₁, hk]
        · rfl
        · rfl)
      (h₁.tm.m : h₁.tm.Λ → Turing.TM2.Stmt (fun k ↦ Γ' (injK₁ k)) h₁.tm.Λ h₁.tm.σ) prog
      (fun _ ↦ rfl) hout₁.steps (by exact hout₁.evals_in_steps)⟩
  have hcfg₁_end : Turing.liftCfg injK₁ injΛ₁ (some (.inr false))
      (fun v ↦ (v, h₂.tm.initialState, none, none)) mkStk₁ halt₁ =
      (⟨some (.inr false), v₀,
        Function.update (Function.update emptyStk (injK₁ h₁.tm.k₁) out₁) (.inr ()) []⟩ :
        Turing.TM2.Cfg Γ' (Turing.CompΛ h₁.tm.Λ h₂.tm.Λ) _) :=
    Turing.cfg_ext rfl rfl fun
      | .inl (.inl k) => by
        dsimp only [Turing.liftCfg, mkStk₁, halt₁, Turing.haltList, emptyStk]
        rw [Function.update_of_ne (fun h : Sum.inl (Sum.inl k) = Sum.inr () ↦ nomatch h)]
        by_cases hk : k = h₁.tm.k₁
        · subst hk; simp [injK₁]
        · rw [Function.update_of_ne (fun h : Sum.inl (Sum.inl k) = injK₁ h₁.tm.k₁ ↦
            hk (Sum.inl.inj (Sum.inl.inj h)))]; simp [hk]
      | .inl (.inr _) | .inr () => rfl
  rw [hcfg₁_end] at hp₁
  have hp_rev₁ := Turing.exists_iterate_transferStmt prog (injK₁ h₁.tm.k₁) (.inr ())
    (fun h ↦ nomatch h) h₁.outputAlphabet (fun s ↦ s.2.2.1)
    (fun o ↦ (h₁.tm.initialState, h₂.tm.initialState, o, none)) v₀ (fun _ ↦ rfl) rfl (.inr false)
    (some (.inr true)) (Turing.sampleOpt αΓ) Turing.sampleOpt_isSome rfl emptyStk
    (out₁ : List (Γ' (injK₁ h₁.tm.k₁))) ([] : List (Γ' (.inr ())))
  have hout₁_map : out₁.reverse.map h₁.outputAlphabet ++ [] = mid.reverse := by
    simp [out₁, ← List.map_reverse]
  rw [hout₁_map] at hp_rev₁
  have hstk_mid :
      Function.update (Function.update emptyStk (injK₁ h₁.tm.k₁) []) (.inr ()) mid.reverse =
      Function.update (Function.update emptyStk (.inr ()) mid.reverse) (injK₂ h₂.tm.k₀) [] := by
    funext j; rcases j with ((k | k) | ⟨⟩)
    · rw [Function.update_of_ne (fun h : Sum.inl (Sum.inl k) = Sum.inr () ↦ nomatch h),
        Function.update_of_ne (fun h : Sum.inl (Sum.inl k) = injK₂ h₂.tm.k₀ ↦ nomatch h),
        Function.update_of_ne (fun h : Sum.inl (Sum.inl k) = Sum.inr () ↦ nomatch h)]
      by_cases hk : k = h₁.tm.k₁
      · subst hk; simp [emptyStk, injK₁]
      · rw [Function.update_of_ne (fun h : Sum.inl (Sum.inl k) = injK₁ h₁.tm.k₁ ↦
          hk (Sum.inl.inj (Sum.inl.inj h)))]
    · rw [Function.update_of_ne (fun h : Sum.inl (Sum.inr k) = Sum.inr () ↦ nomatch h),
        Function.update_of_ne (fun h : Sum.inl (Sum.inr k) = injK₁ h₁.tm.k₁ ↦ nomatch h)]
      by_cases hk : k = h₂.tm.k₀
      · subst hk; simp [emptyStk, injK₂]
      · rw [Function.update_of_ne (fun h : Sum.inl (Sum.inr k) = injK₂ h₂.tm.k₀ ↦
          hk (Sum.inr.inj (Sum.inl.inj h)))]; rfl
    · rw [Function.update_self,
        Function.update_of_ne (a := (Sum.inr () : K')) (a' := injK₂ h₂.tm.k₀)
          (fun h ↦ nomatch h), Function.update_self]
  rw [hstk_mid] at hp_rev₁
  rcases Turing.exists_iterate_trans hp₁ hp_rev₁ with ⟨s, hs, hev⟩
  have hout₁_len : out₁.length = (ea (g x)).length := by simp [out₁, mid]
  exact ⟨s, by omega, hev⟩

/-- Key polynomial-magnitude collapse theorem: composing a polynomial-time map `g : α₀ → α` with a
pseudo-polynomial-time map `f : α → β` whose numeric magnitude `val (g x)` is polynomially bounded
in `(e₀ x).length` yields a genuine polynomial-time map `f ∘ g`. -/
theorem ComputableInPseudoPolyTime.comp_poly_val {α₀ α β α₀Γ αΓ βΓ : Type}
    {e₀ : α₀ → List α₀Γ} {ea : α → List αΓ} {val : α → ℕ} {eb : β → List βΓ}
    {g : α₀ → α} {f : α → β}
    (hg : ComputableInPolyTime e₀ ea g) (hf : ComputableInPseudoPolyTime ea val eb f)
    (hval : ∃ q : Polynomial ℕ, ∀ x : α₀, val (g x) ≤ q.eval (e₀ x).length) :
    ComputableInPolyTime e₀ eb (f ∘ g) := by
  rcases computableInPolyTime_iff.mp hg with ⟨h₁⟩; rcases hf with ⟨h₂, pf, hpf⟩
  rcases hval with ⟨q, hq⟩
  let _ := h₁.tm.kDecidableEq; let _ := h₂.tm.kDecidableEq
  let _ := h₁.tm.kFin; let _ := h₂.tm.kFin
  let _ := h₁.tm.ΛFin; let _ := h₂.tm.ΛFin; let _ := h₁.tm.σFin; let _ := h₂.tm.σFin
  let _ := h₁.tm.Γk₀Fin; let _ := h₂.tm.Γk₀Fin
  let _ : Fintype αΓ := Fintype.ofEquiv _ h₂.inputAlphabet
  let K' := Turing.CompK h₁.tm.K h₂.tm.K; let Γ' := Turing.compΓ h₁.tm.Γ h₂.tm.Γ αΓ
  let Λ' := Turing.CompΛ h₁.tm.Λ h₂.tm.Λ
  let σ' := h₁.tm.σ × h₂.tm.σ × Option αΓ × Option (h₂.tm.Γ h₂.tm.k₀)
  let v₀ : σ' := (h₁.tm.initialState, h₂.tm.initialState, none, none)
  let injK₁ : h₁.tm.K → K' := Sum.inl ∘ Sum.inl; let injK₂ : h₂.tm.K → K' := Sum.inl ∘ Sum.inr
  let injΛ₁ : h₁.tm.Λ → Λ' := Sum.inl ∘ Sum.inl; let injΛ₂ : h₂.tm.Λ → Λ' := Sum.inl ∘ Sum.inr
  let prog : Λ' → Turing.TM2.Stmt Γ' Λ' σ' := compPseudoProg h₁ h₂
  let B₁ := h₁.outputBoundPoly
  let pTime : Polynomial ℕ := h₁.time + Polynomial.C 2 * B₁ + Polynomial.C 2 + pf.comp (B₁ + q)
  let instΓk₀ : Fintype (Γ' (injK₁ h₁.tm.k₀)) := h₁.tm.Γk₀Fin
  refine computableInPolyTime_iff.mpr
    ⟨{ tm := { K := K', k₀ := injK₁ h₁.tm.k₀, k₁ := injK₂ h₂.tm.k₁, Γ := Γ', Λ := Λ',
               main := injΛ₁ h₁.tm.main, σ := σ', initialState := v₀, Γk₀Fin := instΓk₀, m := prog }
       inputAlphabet := h₁.inputAlphabet, outputAlphabet := h₂.outputAlphabet, time := pTime
       outputsFun := fun x ↦ ?_ }⟩
  let in₁ := (e₀ x).map h₁.inputAlphabet.invFun; let mid := ea (g x)
  let in₂ := mid.map h₂.inputAlphabet.invFun
  let out₂ := (eb (f (g x))).map h₂.outputAlphabet.invFun
  let mkStk₁ : (∀ k, List (h₁.tm.Γ k)) → ∀ k', List (Γ' k') :=
    fun S ↦ fun | .inl (.inl k) => S k | .inl (.inr _) | .inr () => []
  let mkStk₂ : (∀ k, List (h₂.tm.Γ k)) → ∀ k', List (Γ' k') :=
    fun S ↦ fun | .inl (.inr k) => S k | .inl (.inl _) | .inr () => []
  let emptyStk : ∀ k', List (Γ' k') := fun _ ↦ []
  let init₁ : Turing.TM2.Cfg h₁.tm.Γ h₁.tm.Λ h₁.tm.σ := Turing.initList h₁.tm in₁
  let init₂ : Turing.TM2.Cfg h₂.tm.Γ h₂.tm.Λ h₂.tm.σ := Turing.initList h₂.tm in₂
  let halt₂ : Turing.TM2.Cfg h₂.tm.Γ h₂.tm.Λ h₂.tm.σ := Turing.haltList h₂.tm out₂
  have hp_p1 := compPseudoProg_phase1 h₁ h₂ x
  have hp_rev₂ := Turing.exists_iterate_transferStmt prog (.inr ()) (injK₂ h₂.tm.k₀)
    (fun h ↦ nomatch h) h₂.inputAlphabet.symm (fun s ↦ s.2.2.2)
    (fun o ↦ (h₁.tm.initialState, h₂.tm.initialState, none, o)) v₀ (fun _ ↦ rfl) rfl (.inr true)
    (some (injΛ₂ h₂.tm.main)) (Turing.sampleOpt (h₂.tm.Γ h₂.tm.k₀)) Turing.sampleOpt_isSome rfl
    emptyStk (mid.reverse : List (Γ' (.inr ()))) ([] : List (Γ' (injK₂ h₂.tm.k₀)))
  have hmid_map : mid.reverse.reverse.map h₂.inputAlphabet.symm ++ [] = in₂ := by simp [in₂]
  rw [hmid_map] at hp_rev₂
  have hcfg₂_start : (⟨some (injΛ₂ h₂.tm.main), v₀,
        Function.update (Function.update emptyStk (.inr ()) []) (injK₂ h₂.tm.k₀) in₂⟩ :
        Turing.TM2.Cfg Γ' Λ' σ') =
      Turing.liftCfg injK₂ injΛ₂ none (fun v ↦ (h₁.tm.initialState, v, none, none)) mkStk₂ init₂ :=
    Turing.cfg_ext rfl rfl fun
      | .inl (.inl _) | .inr () => rfl
      | .inl (.inr k) => by
        dsimp only [Turing.liftCfg, mkStk₂, init₂, Turing.initList, emptyStk]
        by_cases hk : k = h₂.tm.k₀
        · subst hk; simp [injK₂]
        · rw [Function.update_of_ne (fun h : Sum.inl (Sum.inr k) = injK₂ h₂.tm.k₀ ↦
            hk (Sum.inr.inj (Sum.inl.inj h))),
            Function.update_of_ne (fun h : Sum.inl (Sum.inr k) = Sum.inr () ↦ nomatch h)]
          simp [hk]
  rw [hcfg₂_start] at hp_rev₂
  let hout₂ := Classical.choice (hpf (g x))
  have hp₂ : ∃ s ≤ pf.eval (mid.length + val (g x)),
      (flip bind (Turing.TM2.step prog))^[s]
        (some (Turing.liftCfg injK₂ injΛ₂ none
          (fun v ↦ (h₁.tm.initialState, v, none, none)) mkStk₂ init₂)) =
        some (Turing.liftCfg injK₂ injΛ₂ none
          (fun v ↦ (h₁.tm.initialState, v, none, none)) mkStk₂ halt₂) :=
    ⟨hout₂.steps, hout₂.steps_le_m, Turing.iterate_liftStmt injK₂ injΛ₂ none
      (fun s ↦ s.2.1) (fun s v ↦ (s.1, v, s.2.2)) (fun v ↦ (h₁.tm.initialState, v, none, none))
      (fun _ ↦ rfl) (fun _ _ ↦ rfl) mkStk₂ (fun _ _ ↦ rfl)
      (fun S k u ↦ by
        funext j; rcases j with ((_ | k') | ⟨⟩)
        · rfl
        · by_cases hk : k' = k
          · subst hk; simp [mkStk₂, injK₂]
          · rw [Function.update_of_ne (a := Sum.inl (Sum.inr k')) (a' := injK₂ k)
              (fun h ↦ hk (Sum.inr.inj (Sum.inl.inj h)))]; simp [mkStk₂, hk]
        · rfl)
      (h₂.tm.m : h₂.tm.Λ → Turing.TM2.Stmt (fun k ↦ Γ' (injK₂ k)) h₂.tm.Λ h₂.tm.σ) prog
      (fun _ ↦ rfl) hout₂.steps (by exact hout₂.evals_in_steps)⟩
  have hev_final : ∃ s ≤ pTime.eval (e₀ x).length,
      (flip bind (Turing.TM2.step prog))^[s]
        (some (Turing.liftCfg injK₁ injΛ₁ (some (.inr false))
          (fun v ↦ (v, h₂.tm.initialState, none, none)) mkStk₁ init₁)) =
        some (Turing.liftCfg injK₂ injΛ₂ none
          (fun v ↦ (h₁.tm.initialState, v, none, none)) mkStk₂ halt₂) := by
    rcases Turing.exists_iterate_trans (Turing.exists_iterate_trans hp_p1 hp_rev₂) hp₂ with
        ⟨s, hs, hev⟩
    have hmid_le : mid.length ≤ B₁.eval (e₀ x).length := h₁.length_output_le x
    have ht2_le : pf.eval (mid.length + val (g x)) ≤ (pf.comp (B₁ + q)).eval (e₀ x).length := by
      rw [Polynomial.eval_comp, Polynomial.eval_add]
      exact pf.monotone_eval_nat (Nat.add_le_add hmid_le (hq x))
    have hmrev_len : mid.reverse.length = mid.length := List.length_reverse
    have hmid_eq : (ea (g x)).length = mid.length := rfl
    refine ⟨s, hs.trans ?_, hev⟩
    simp only [pTime, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]; omega
  refine @Turing.outputsInTimeOfExists K' _ _ (injK₁ h₁.tm.k₀) (injK₂ h₂.tm.k₁) Γ' instΓk₀ Λ' _
    (injΛ₁ h₁.tm.main) σ' _ v₀ prog (in₁ : List (Γ' (injK₁ h₁.tm.k₀)))
    (out₂ : List (Γ' (injK₂ h₂.tm.k₁))) (pTime.eval (e₀ x).length)
    (Turing.liftCfg injK₁ injΛ₁ (some (.inr false))
      (fun v ↦ (v, h₂.tm.initialState, none, none)) mkStk₁ init₁)
    (Turing.liftCfg injK₂ injΛ₂ none
      (fun v ↦ (h₁.tm.initialState, v, none, none)) mkStk₂ halt₂)
    ⟨rfl, rfl, by simp [Turing.liftCfg, mkStk₁, init₁, Turing.initList, injK₁], fun j hj ↦ ?_⟩
    ⟨rfl, rfl, by simp [Turing.liftCfg, mkStk₂, halt₂, Turing.haltList, injK₂], fun j hj ↦ ?_⟩
    hev_final
  · rcases j with ((k | _) | ⟨⟩)
    · simp [Turing.liftCfg, mkStk₁, init₁, Turing.initList,
        show k ≠ h₁.tm.k₀ from fun h ↦ hj (h ▸ rfl)]
    · rfl
    · rfl
  · rcases j with ((_ | k) | ⟨⟩)
    · rfl
    · simp [Turing.liftCfg, mkStk₂, halt₂, Turing.haltList,
        show k ≠ h₂.tm.k₁ from fun h ↦ hj (h ▸ rfl)]
    · rfl

/-! ### Section 2: Concrete Magnitude & Pseudo-Polynomial vs Polynomial Separation -/

/-- Constant polynomial `2 ^ k` in `RatPolyOfDegreeLE d` has exponential numeric value `2 ^ k`
despite linear binary encoding size. -/
theorem ratPolyMaxNumericValue_const_pow_two (d n k : ℕ) :
    ratPolyMaxNumericValue
      (⟨n, ⟨MvPolynomial.C (2 ^ k : ℚ), (MvPolynomial.totalDegree_C (2 ^ k : ℚ)).trans_le
        (Nat.zero_le d)⟩⟩ : RatPolyOfDegreeLE d) = 2 ^ k := by
  let c : ℚ := (2 ^ k : ℚ)
  let P : RatPolyOfDegreeLE d :=
    ⟨n, ⟨MvPolynomial.C c, (MvPolynomial.totalDegree_C c).trans_le (Nat.zero_le d)⟩⟩
  have hc_ne : c ≠ 0 := by positivity
  have hc_parts : c.num.natAbs = 2 ^ k ∧ c.den = 1 := by
    have hcast : c = ((2 ^ k : ℕ) : ℚ) := by simp [c]
    rw [hcast]; exact ⟨rfl, rfl⟩
  have hc0 : (MvPolynomial.C c : MvPolynomial (Fin n) ℚ).coeff 0 = c := by
    rw [MvPolynomial.coeff_C]; simp
  apply le_antisymm
  · rw [ratPolyMaxNumericValue_le_iff]; intro s hs
    by_cases hs0 : s = 0
    · subst hs0
      change ((MvPolynomial.C c).coeff 0).num.natAbs ≤ _ ∧ ((MvPolynomial.C c).coeff 0).den ≤ _
      rw [hc0, hc_parts.1, hc_parts.2]; exact ⟨le_rfl, Nat.one_le_two_pow⟩
    · exfalso; apply hs
      change (MvPolynomial.C c).coeff s = 0; rw [MvPolynomial.coeff_C]; simp [Ne.symm hs0]
  · change 2 ^ k ≤ ratPolyMaxNumericValue P; by_contra hlt
    have hle : ratPolyMaxNumericValue P ≤ 2 ^ k - 1 := by omega
    have h0 := (ratPolyMaxNumericValue_le_iff P (2 ^ k - 1)).mp hle 0
      (by change (MvPolynomial.C c).coeff 0 ≠ 0; rw [hc0]; exact hc_ne)
    have h0_num : ((MvPolynomial.C c : MvPolynomial (Fin n) ℚ).coeff 0).num.natAbs ≤ 2 ^ k - 1 :=
      h0.1
    rw [hc0, hc_parts.1] at h0_num; have := Nat.one_le_two_pow (n := k); omega

private lemma encodeBinaryNat_nonempty_last_true (m : ℕ) (hm : m ≠ 0) :
    ∃ pre, encodeBinaryNat m = pre ++ [true] := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm1 : m = 1
    · subst hm1; exact ⟨[], by simp [encodeBinaryNat_def, Nat.one_bits]⟩
    · obtain ⟨pre, hpre⟩ :=
        ih (m / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hm) (by decide)) (by omega)
      exact ⟨decide (m % 2 = 1) :: pre,
        by rw [encodeBinaryNat_eq_cons_of_ne m hm, hpre, List.cons_append]⟩

private lemma leading_ones_decomp (bs : List Bool) :
    ∃ j rest, (rest = [] ∨ ∃ r0 rs, rest = false :: r0 :: rs ∨ rest = [false]) ∧
      bs = List.replicate j true ++ rest ∧
      succBinaryBits bs = List.replicate j false ++ true :: rest.tail := by
  induction bs with
  | nil => exact ⟨0, [], Or.inl rfl, rfl, rfl⟩
  | cons b bs ih =>
    cases b
    · refine ⟨0, false :: bs, Or.inr ?_, rfl, rfl⟩
      cases bs with
      | nil => exact ⟨false, [], Or.inr rfl⟩
      | cons r0 rs => exact ⟨r0, rs, Or.inl rfl⟩
    · obtain ⟨j, rest, hr, h1, h2⟩ := ih
      exact ⟨j + 1, rest, hr, by rw [List.replicate_succ, List.cons_append, ← h1],
        by rw [succBinaryBits_cons_true, h2, List.replicate_succ, List.cons_append]⟩

private def decUnaryProg : Fin 4 → Turing.TM2.Stmt (fun _ : Fin 3 ↦ Bool) (Fin 4) (Option Bool)
  | 0 => .pop 0 (fun _ o ↦ o) (.branch (fun s ↦ s.isSome)
      (.branch (fun s ↦ s == some true) (.push 2 (fun _ ↦ true) (.goto fun _ ↦ 1))
        (.push 1 (fun _ ↦ true) (.goto fun _ ↦ 0))) (.goto fun _ ↦ 3))
  | 1 => .peek 0 (fun _ o ↦ o)
      (.branch (fun s ↦ s.isSome) (.push 0 (fun _ ↦ false) (.goto fun _ ↦ 2)) (.goto fun _ ↦ 2))
  | 2 => .pop 1 (fun _ o ↦ o)
      (.branch (fun s ↦ s.isSome)
        (.push 0 (fun s ↦ s.getD false) (.goto fun _ ↦ 2)) (.goto fun _ ↦ 0))
  | 3 => .pop 1 (fun _ o ↦ o) (.branch (fun s ↦ s.isSome) (.goto fun _ ↦ 3) .halt)

private def decStk (s0 s1 s2 : List Bool) : Fin 3 → List Bool | 0 => s0 | 1 => s1 | 2 => s2

private lemma decStk_upd0 (s0 s1 s2 u : List Bool) :
    Function.update (decStk s0 s1 s2) 0 u = decStk u s1 s2 := by funext i; fin_cases i <;> rfl

private lemma decStk_upd1 (s0 s1 s2 u : List Bool) :
    Function.update (decStk s0 s1 s2) 1 u = decStk s0 u s2 := by funext i; fin_cases i <;> rfl

private lemma decStk_upd2 (s0 s1 s2 u : List Bool) :
    Function.update (decStk s0 s1 s2) 2 u = decStk s0 s1 u := by funext i; fin_cases i <;> rfl

/-- Unary expansion `n ↦ List.replicate n true` from binary input `encodeBinaryNat n` is
computable in pseudo-polynomial time relative to numeric magnitude `id : ℕ → ℕ`. -/
theorem computableInPseudoPolyTime_replicate_encodeBinaryNat :
    ComputableInPseudoPolyTime encodeBinaryNat (id : ℕ → ℕ) (id : List Bool → List Bool)
      (fun n : ℕ ↦ List.replicate n true) := by
  let M : Turing.TM2ComputableAux Bool Bool :=
    { tm := { K := Fin 3, k₀ := 0, k₁ := 2, Γ := fun _ ↦ Bool, Λ := Fin 4, main := 0,
              σ := Option Bool, initialState := none, m := decUnaryProg }
      inputAlphabet := Equiv.refl Bool, outputAlphabet := Equiv.refl Bool }
  have hrep_snoc : ∀ k a (s : List Bool),
      List.replicate k a ++ a :: s = List.replicate (k + 1) a ++ s :=
    fun k a s ↦ by induction k with | zero => rfl | succ _ ih => simp [List.replicate_succ, ih]
  have hpop0 : ∀ j tail s1 s2 st,
      (flip bind (Turing.TM2.step decUnaryProg))^[j]
        (some ⟨some 0, st, decStk (List.replicate j false ++ tail) s1 s2⟩) =
        some ⟨some 0, if j = 0 then st else some false,
          decStk tail (List.replicate j true ++ s1) s2⟩ := by
    intro j; induction j with
    | zero => intro _ _ _ _; rfl
    | succ j ih =>
      intro tail s1 s2 st; rw [Function.iterate_succ_apply, List.replicate_succ, List.cons_append]
      have h1 : flip bind (Turing.TM2.step decUnaryProg)
          (some ⟨some 0, st, decStk (false :: (List.replicate j false ++ tail)) s1 s2⟩) =
          some ⟨some 0, some false, decStk (List.replicate j false ++ tail) (true :: s1) s2⟩ := by
        simp [flip, Turing.TM2.step, Turing.TM2.stepAux, decUnaryProg, decStk,
          decStk_upd0, decStk_upd1]
      rw [h1, ih tail (true :: s1) s2 (some false), hrep_snoc]; cases j <;> rfl
  have hpop2 : ∀ j s0 s2 st,
      (flip bind (Turing.TM2.step decUnaryProg))^[j + 1]
        (some ⟨some 2, st, decStk s0 (List.replicate j true) s2⟩) =
        some ⟨some 0, none, decStk (List.replicate j true ++ s0) [] s2⟩ := by
    intro j; induction j with
    | zero =>
      intro _ _ _
      simp [flip, Turing.TM2.step, Turing.TM2.stepAux, decUnaryProg, decStk, decStk_upd1]
    | succ j ih =>
      intro s0 s2 st; rw [Function.iterate_succ_apply, List.replicate_succ]
      have h1 : flip bind (Turing.TM2.step decUnaryProg)
          (some ⟨some 2, st, decStk s0 (true :: List.replicate j true) s2⟩) =
          some ⟨some 2, some true, decStk (true :: s0) (List.replicate j true) s2⟩ := by
        simp [flip, Turing.TM2.step, Turing.TM2.stepAux, decUnaryProg, decStk,
          decStk_upd0, decStk_upd1]
      rw [h1, ih (true :: s0) s2 (some true), hrep_snoc, List.replicate_succ, List.cons_append]
  have hpass : ∀ k s2 st, ∃ s ≤ 2 * (encodeBinaryNat (k + 1)).length + 3,
      (flip bind (Turing.TM2.step decUnaryProg))^[s]
        (some ⟨some 0, st, decStk (encodeBinaryNat (k + 1)) [] s2⟩) =
        some ⟨some 0, none, decStk (encodeBinaryNat k) [] (true :: s2)⟩ := by
    intro k s2 st; rw [← succBinaryBits_encodeBinaryNat k]
    obtain ⟨j, rest, hrc, hbk, hsucc⟩ := leading_ones_decomp (encodeBinaryNat k)
    have hnot_single : rest ≠ [false] := by
      rintro rfl; have hk0 : k ≠ 0 := by intro hk0; subst hk0; simp at hbk
      obtain ⟨pre, hpre⟩ := encodeBinaryNat_nonempty_last_true k hk0
      rw [hbk] at hpre; have hlast := congrArg List.getLast? hpre; simp at hlast
    rw [hsucc]; refine ⟨(((j + 1) + 1) + 1) + j, by simp; omega, ?_⟩
    rw [Function.iterate_add_apply, hpop0 j (true :: rest.tail) [] s2 st, List.append_nil,
      Function.iterate_add_apply]
    have hs1 : (flip bind (Turing.TM2.step decUnaryProg))^[1]
        (some ⟨some 0, if j = 0 then st else some false,
          decStk (true :: rest.tail) (List.replicate j true) s2⟩) =
        some ⟨some 1, some true, decStk rest.tail (List.replicate j true) (true :: s2)⟩ := by
      simp [flip, Turing.TM2.step, Turing.TM2.stepAux, decUnaryProg, decStk,
        decStk_upd0, decStk_upd2]
    rw [hs1, Function.iterate_add_apply]
    rcases hrc with rfl | ⟨r0, rs, rfl | rfl⟩
    · have hs2 : (flip bind (Turing.TM2.step decUnaryProg))^[1]
          (some ⟨some 1, some true, decStk [] (List.replicate j true) (true :: s2)⟩) =
          some ⟨some 2, none, decStk [] (List.replicate j true) (true :: s2)⟩ := by
        simp [flip, Turing.TM2.step, Turing.TM2.stepAux, decUnaryProg, decStk]
      rw [List.append_nil] at hbk
      rw [List.tail_nil, hs2, hpop2 j [] (true :: s2) none, List.append_nil, ← hbk]
    · have hs2 : (flip bind (Turing.TM2.step decUnaryProg))^[1]
          (some ⟨some 1, some true, decStk (r0 :: rs) (List.replicate j true) (true :: s2)⟩) =
          some ⟨some 2, some r0,
            decStk (false :: r0 :: rs) (List.replicate j true) (true :: s2)⟩ := by
        simp [flip, Turing.TM2.step, Turing.TM2.stepAux, decUnaryProg, decStk, decStk_upd0]
      rw [List.tail_cons, hs2, hpop2 j (false :: r0 :: rs) (true :: s2) (some r0), ← hbk]
    · exact absurd rfl hnot_single
  have hlen_mono : ∀ k, (encodeBinaryNat k).length ≤ (encodeBinaryNat (k + 1)).length := by
    intro k; rw [← succBinaryBits_encodeBinaryNat k]; generalize encodeBinaryNat k = bs
    induction bs with | nil => simp | cons b _ ih => cases b <;> simp [ih]
  have hrun : ∀ n s2 st, ∃ s ≤ n * (2 * (encodeBinaryNat n).length + 3) + 2,
      (flip bind (Turing.TM2.step decUnaryProg))^[s]
        (some ⟨some 0, st, decStk (encodeBinaryNat n) [] s2⟩) =
        some ⟨none, none, decStk [] [] (List.replicate n true ++ s2)⟩ := by
    intro n; induction n with
    | zero =>
      intro s2 st; refine ⟨2, by omega, ?_⟩
      simp [encodeBinaryNat_zero, Function.iterate_succ_apply, flip, Turing.TM2.step,
        Turing.TM2.stepAux, decUnaryProg, decStk, decStk_upd0, decStk_upd1]
    | succ k ih =>
      intro s2 st
      obtain ⟨s1, hs1, hev1⟩ := hpass k s2 st
      obtain ⟨s2', hs2', hev2⟩ := ih (true :: s2) none
      have hlk := hlen_mono k
      have hmul : k * (2 * (encodeBinaryNat k).length + 3) ≤
          k * (2 * (encodeBinaryNat (k + 1)).length + 3) :=
        Nat.mul_le_mul_left k (by omega)
      refine ⟨s2' + s1, by rw [Nat.succ_mul]; omega, ?_⟩
      rw [Function.iterate_add_apply, hev1, hev2, hrep_snoc]
  refine ⟨M, Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 3 * Polynomial.X + Polynomial.C 2,
    fun n ↦ ?_⟩
  obtain ⟨s, hs, hev⟩ := hrun n [] none; rw [List.append_nil] at hev
  let N := (encodeBinaryNat n).length + n
  have hbound : s ≤ (Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 3 * Polynomial.X +
      Polynomial.C 2).eval N := by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X]
    have hprod : n * (2 * (encodeBinaryNat n).length + 3) ≤ N * (2 * N + 3) :=
      Nat.mul_le_mul (Nat.le_add_left n _)
        (by have := Nat.le_add_right (encodeBinaryNat n).length n; omega)
    nlinarith
  exact ⟨@Turing.outputsInTimeOfExists (Fin 3) _ _ 0 2 (fun _ ↦ Bool) inferInstance (Fin 4) _ 0
    (Option Bool) _ none decUnaryProg ((encodeBinaryNat n).map (Equiv.refl Bool).invFun)
    ((List.replicate n true).map (Equiv.refl Bool).invFun) _
    ⟨some 0, none, decStk (encodeBinaryNat n) [] []⟩
    ⟨none, none, decStk [] [] (List.replicate n true)⟩
    ⟨rfl, rfl, by simp [decStk], fun j hj ↦ by fin_cases j <;> simp_all [decStk]⟩
    ⟨rfl, rfl, by simp [decStk], fun j hj ↦ by fin_cases j <;> simp_all [decStk]⟩ ⟨s, hbound, hev⟩⟩

private lemma exists_pow_two_gt_poly (B : Polynomial ℕ) : ∃ m : ℕ, B.eval (m + 1) < 2 ^ m := by
  let C := B.eval 1 + 1; let D := B.natDegree
  have hpoly_le : ∀ x ≥ 1, B.eval x ≤ B.eval 1 * x ^ D := fun x hx ↦ by
    rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [Finset.mem_range] at hi; rw [one_pow, mul_one]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hx (by omega))
  have hlin : ∀ n : ℕ, 3 * n + 1 ≤ 2 ^ (n + 2) := fun n ↦ by
    induction n with
    | zero => decide
    | succ n ih =>
      have : 4 ≤ 2 ^ (n + 2) := by
        rw [show n + 2 = n + 0 + 2 by omega, pow_add]
        simp only [add_zero, Nat.reducePow, Nat.ofNat_pos, le_mul_iff_one_le_left]
        exact Nat.one_le_two_pow
      rw [show n + 1 + 2 = (n + 2) + 1 by omega, pow_succ]; omega
  have hsq : ∀ n : ℕ, n ^ 2 < 2 ^ (n + 2) := fun n ↦ by
    induction n with
    | zero => decide
    | succ n ih =>
      have := hlin n; rw [show n + 1 + 2 = (n + 2) + 1 by omega, pow_succ 2 (n + 2)]
      have hexp : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
      rw [hexp]; omega
  let S := C + D; let n := S + 6; let r := n + 2
  have hr_pos : 1 ≤ 2 ^ r := Nat.one_le_two_pow; let m := 2 ^ r - 1
  have hCD : C + r * D + 1 ≤ n ^ 2 := by
    have hmul : r * D ≤ (S + 8) * S := Nat.mul_le_mul_left r (by omega)
    have hid : (S + (S + 8) * S + 1) + (3 * S + 35) = n ^ 2 := by simp only [n]; ring
    have hC : C ≤ S := by omega
    omega
  have hle_m : C + r * D ≤ m := by have h1 := hsq n; simp only [m, r] at *; omega
  refine ⟨m, ?_⟩
  calc B.eval (m + 1) ≤ B.eval 1 * (m + 1) ^ D := hpoly_le (m + 1) (by omega)
    _ < C * (m + 1) ^ D := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    _ = C * 2 ^ (r * D) := by rw [show m + 1 = 2 ^ r by omega, ← pow_mul]
    _ < 2 ^ C * 2 ^ (r * D) := Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity)
    _ = 2 ^ (C + r * D) := (pow_add 2 C (r * D)).symm
    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hle_m

/-- Unary expansion `n ↦ List.replicate n true` is not computable in polynomial time from the
binary encoding `encodeBinaryNat n`. -/
theorem not_computableInPolyTime_replicate_encodeBinaryNat :
    ¬ ComputableInPolyTime encodeBinaryNat (id : List Bool → List Bool)
        (fun n : ℕ ↦ List.replicate n true) := by
  intro hf
  obtain ⟨B, hB⟩ := hf.exists_output_length_poly
  obtain ⟨m, hm⟩ := exists_pow_two_gt_poly B
  have hlen : (encodeBinaryNat (2 ^ m)).length = m + 1 := by
    have h1 := encodeBinaryNat_pow_two_mul m 1; simp only [mul_one, one_ne_zero, ↓reduceIte] at h1
    rw [h1, List.length_append, List.length_replicate, encodeBinaryNat_def, Nat.one_bits]; rfl
  have hle := hB (2 ^ m); simp only [id_eq, List.length_replicate, hlen] at hle; omega

/-- Unconditional strict separation between `ComputableInPseudoPolyTime` and
`ComputableInPolyTime` on `encodeBinaryNat`. -/
theorem exists_computableInPseudoPolyTime_not_computableInPolyTime :
    ∃ f : ℕ → List Bool,
      ComputableInPseudoPolyTime encodeBinaryNat (id : ℕ → ℕ) (id : List Bool → List Bool) f ∧
      ¬ ComputableInPolyTime encodeBinaryNat (id : List Bool → List Bool) f :=
  ⟨fun n ↦ List.replicate n true, computableInPseudoPolyTime_replicate_encodeBinaryNat,
    not_computableInPolyTime_replicate_encodeBinaryNat⟩

end Computability
