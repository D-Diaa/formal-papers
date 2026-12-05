module

public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import PaperLib.Computability.Complexity.Partition
public import PaperLib.Computability.Complexity.PolynomialTime.Defs
public import Mathlib.Computability.Partrec

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.FinCases

import all PaperLib.Computability.Complexity.PolynomialTime.Basic

/-!
# Fixed-Parameter Tractability and FPT-Reductions

This module develops instance-dependent time complexity for multi-stack Turing machines
(`Turing.FinTM2`), fixed-parameter tractable function computation
(`Computability.ComputableInFPTTime`), the parameterized decision complexity class
$\mathrm{FPT}$ (`Computability.InFPT`), and fixed-parameter tractable many-one reductions
(`Computability.FPTReducible`).

## Main declarations

- `Turing.TM2ComputableInParamTime`: multi-stack Turing machine computation with an
  instance-dependent step budget `T : α → ℕ`, together with monotone weakening (`mono`),
  syntactic output-length bounds (`length_output_le`), coercion from polynomial-time machines
  (`of_polyTime`), sequential splicing (`comp`), and Cartesian pairing (`prodMk`).
- `Computability.encodeParam`: canonical disjoint-sum encoding of parameterized pairs
  `α × ℕ` pairing an instance encoding `ea` with the binary encoding `encodeBinaryNat` of the
  parameter, together with length and injectivity theorems.
- `Computability.ComputableInFPTTime`: fixed-parameter tractable function computation in time
  $g(\kappa(x)) \cdot (|e_\alpha(x)| + 1)^c$ for computable $g : \mathbb{N} \to \mathbb{N}$
  and constant $c : \mathbb{N}$, its polynomial-factor equivalence
  (`computableInFPTTime_iff_exists_poly`), inclusion from `ComputableInPolyTime`, output-length
  bounds, and closure under parameter-bounded composition and Cartesian pairing.
- `Computability.InFPT`: parameterized decision class $\mathrm{FPT}$, inclusion
  $\mathrm{P} \subseteq \mathrm{FPT}$ (`InP.inFPT`), Boolean closure (`empty`, `univ`,
  `compl`, `union`, `inter`), and downward closure under FPT-reductions (`of_fptReducible`).
- `Computability.FPTReducible`: parameterized many-one FPT-reductions, reflexivity,
  transitivity, coercion from polynomial-time reductions with computable parameter bounds,
  and standard `ParamLanguage` conveniences and non-vacuity witnesses.
-/

public section

namespace Turing

open Computability StateTransition

/-- Multi-stack Turing machine computation of `f : α → β` relative to encodings `(ea, eb)` within
an instance-dependent step budget `T : α → ℕ`. -/
structure TM2ComputableInParamTime {α β αΓ βΓ : Type}
    (ea : α → List αΓ) (eb : β → List βΓ) (T : α → ℕ) (f : α → β)
    extends TM2ComputableAux αΓ βΓ where
  /-- On every input `a : α`, the machine outputs the encoded value `eb (f a)` within `T a`
  steps. -/
  outputsFun : ∀ a,
    TM2OutputsInTime tm ((ea a).map inputAlphabet.invFun)
      (some ((eb (f a)).map outputAlphabet.invFun)) (T a)

/-- Monotone weakening of the instance-dependent step budget `T : α → ℕ` for
`TM2ComputableInParamTime`. -/
def TM2ComputableInParamTime.mono {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {T₁ T₂ : α → ℕ} {f : α → β}
    (h : TM2ComputableInParamTime ea eb T₁ f) (hT : ∀ a, T₁ a ≤ T₂ a) :
    TM2ComputableInParamTime ea eb T₂ f where
  toTM2ComputableAux := h.toTM2ComputableAux
  outputsFun a := (h.outputsFun a).mono (hT a)

/-- Definitional unfolding of the underlying machine of `TM2ComputableInParamTime.mono`. -/
lemma TM2ComputableInParamTime.mono_def {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {T₁ T₂ : α → ℕ} {f : α → β}
    (h : TM2ComputableInParamTime ea eb T₁ f) (hT : ∀ a, T₁ a ≤ T₂ a) :
    (h.mono hT).toTM2ComputableAux = h.toTM2ComputableAux := by rfl

/-- Syntactic output-length bound for an instance-dependent multi-stack computation:
`(eb (f a)).length ≤ (ea a).length + T a * h.tm.stepPushBound`. -/
theorem TM2ComputableInParamTime.length_output_le {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {T : α → ℕ} {f : α → β}
    (h : TM2ComputableInParamTime ea eb T f) (a : α) :
    (eb (f a)).length ≤ (ea a).length + T a * h.tm.stepPushBound := by
  have hout := (h.outputsFun a).length_le
  simpa only [List.length_map] using hout

/-- View any polynomial-time multi-stack computation `h : TM2ComputableInPolyTime ea eb f` as an
instance-dependent computation with step budget `fun a ↦ h.time.eval (ea a).length`. -/
@[nolint defsWithUnderscore]
def TM2ComputableInParamTime.of_polyTime {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime ea eb f) :
    TM2ComputableInParamTime ea eb (fun a ↦ h.time.eval (ea a).length) f where
  toTM2ComputableAux := h.toTM2ComputableAux
  outputsFun := h.outputsFun

/-- Definitional unfolding of the underlying machine of
`TM2ComputableInParamTime.of_polyTime`. -/
lemma TM2ComputableInParamTime.of_polyTime_def {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime ea eb f) :
    (TM2ComputableInParamTime.of_polyTime h).toTM2ComputableAux = h.toTM2ComputableAux := by rfl

private abbrev ParamCompK (K₁ K₂ : Type) := (K₁ ⊕ K₂) ⊕ Unit

private abbrev ParamCompΛ (Λ₁ Λ₂ : Type) := (Λ₁ ⊕ Λ₂) ⊕ Bool

private abbrev paramCompΓ {K₁ K₂ : Type} (Γ₁ : K₁ → Type) (Γ₂ : K₂ → Type) (βΓ : Type) :
    ParamCompK K₁ K₂ → Type
  | .inl (.inl k) => Γ₁ k | .inl (.inr k) => Γ₂ k | .inr () => βΓ

/-- Sequential composition of instance-dependent multi-stack machines: if `h₁` computes `f` in
time `T₁` and `h₂` computes `g` in time `T₂`, then `h₁.comp h₂` computes `g ∘ f` in time
`fun a ↦ T₁ a + 2 * (eb (f a)).length + 2 + T₂ (f a)`. -/
noncomputable def TM2ComputableInParamTime.comp {α β γ αΓ βΓ γΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
    {T₁ : α → ℕ} {T₂ : β → ℕ} {f : α → β} {g : β → γ}
    (h₁ : TM2ComputableInParamTime ea eb T₁ f) (h₂ : TM2ComputableInParamTime eb ec T₂ g) :
    TM2ComputableInParamTime ea ec
      (fun a ↦ T₁ a + 2 * (eb (f a)).length + 2 + T₂ (f a)) (g ∘ f) := by
  let _ := h₁.tm.kDecidableEq; let _ := h₂.tm.kDecidableEq
  let _ := h₁.tm.kFin; let _ := h₂.tm.kFin; let _ := h₁.tm.ΛFin; let _ := h₂.tm.ΛFin
  let _ := h₁.tm.σFin; let _ := h₂.tm.σFin; let _ := h₁.tm.Γk₀Fin; let _ := h₂.tm.Γk₀Fin
  let _ : Fintype βΓ := Fintype.ofEquiv _ h₂.inputAlphabet
  let K' := ParamCompK h₁.tm.K h₂.tm.K; let Γ' := paramCompΓ h₁.tm.Γ h₂.tm.Γ βΓ
  let Λ' := ParamCompΛ h₁.tm.Λ h₂.tm.Λ
  let σ' := h₁.tm.σ × h₂.tm.σ × Option βΓ × Option (h₂.tm.Γ h₂.tm.k₀)
  let v₀ : σ' := (h₁.tm.initialState, h₂.tm.initialState, none, none)
  let injK₁ : h₁.tm.K → K' := Sum.inl ∘ Sum.inl; let injK₂ : h₂.tm.K → K' := Sum.inl ∘ Sum.inr
  let injΛ₁ : h₁.tm.Λ → Λ' := Sum.inl ∘ Sum.inl; let injΛ₂ : h₂.tm.Λ → Λ' := Sum.inl ∘ Sum.inr
  let prog : Λ' → TM2.Stmt Γ' Λ' σ' := fun
    | .inl (.inl l) =>
      liftStmt injK₁ injΛ₁ (some (.inr false)) (fun s ↦ s.1) (fun s v ↦ (v, s.2)) (h₁.tm.m l)
    | .inr false =>
      transferStmt (injK₁ h₁.tm.k₁) (.inr ()) h₁.outputAlphabet
        (fun s ↦ s.2.2.1) (fun o ↦ (h₁.tm.initialState, h₂.tm.initialState, o, none)) v₀
        (.inr false) (some (.inr true)) (sampleOpt βΓ)
    | .inr true =>
      transferStmt (.inr ()) (injK₂ h₂.tm.k₀) h₂.inputAlphabet.symm
        (fun s ↦ s.2.2.2) (fun o ↦ (h₁.tm.initialState, h₂.tm.initialState, none, o)) v₀
        (.inr true) (some (injΛ₂ h₂.tm.main)) (sampleOpt (h₂.tm.Γ h₂.tm.k₀))
    | .inl (.inr l) =>
      liftStmt injK₂ injΛ₂ none (fun s ↦ s.2.1) (fun s v ↦ (s.1, v, s.2.2)) (h₂.tm.m l)
  let instΓk₀ : Fintype (Γ' (injK₁ h₁.tm.k₀)) := h₁.tm.Γk₀Fin
  refine
    { tm := { K := K', k₀ := injK₁ h₁.tm.k₀, k₁ := injK₂ h₂.tm.k₁, Γ := Γ',
              Λ := Λ', main := injΛ₁ h₁.tm.main, σ := σ', initialState := v₀,
              Γk₀Fin := instΓk₀, m := prog }
      inputAlphabet := h₁.inputAlphabet, outputAlphabet := h₂.outputAlphabet
      outputsFun := fun a ↦ ?_ }
  let in₁ := (ea a).map h₁.inputAlphabet.invFun; let mid := eb (f a)
  let out₁ := mid.map h₁.outputAlphabet.invFun; let in₂ := mid.map h₂.inputAlphabet.invFun
  let out₂ := (ec (g (f a))).map h₂.outputAlphabet.invFun
  let mkStk₁ : (∀ k, List (h₁.tm.Γ k)) → ∀ k', List (Γ' k') :=
    fun S ↦ fun | .inl (.inl k) => S k | .inl (.inr _) | .inr () => []
  let mkStk₂ : (∀ k, List (h₂.tm.Γ k)) → ∀ k', List (Γ' k') :=
    fun S ↦ fun | .inl (.inr k) => S k | .inl (.inl _) | .inr () => []
  let emptyStk : ∀ k', List (Γ' k') := fun _ ↦ []
  let init₁ : TM2.Cfg h₁.tm.Γ h₁.tm.Λ h₁.tm.σ := initList h₁.tm in₁
  let halt₁ : TM2.Cfg h₁.tm.Γ h₁.tm.Λ h₁.tm.σ := haltList h₁.tm out₁
  let init₂ : TM2.Cfg h₂.tm.Γ h₂.tm.Λ h₂.tm.σ := initList h₂.tm in₂
  let halt₂ : TM2.Cfg h₂.tm.Γ h₂.tm.Λ h₂.tm.σ := haltList h₂.tm out₂
  have hout₁ := h₁.outputsFun a
  have hp₁ : ∃ s ≤ T₁ a,
      (flip bind (TM2.step prog))^[s]
        (some (liftCfg injK₁ injΛ₁ (some (.inr false))
          (fun v ↦ (v, h₂.tm.initialState, none, none)) mkStk₁ init₁)) =
        some (liftCfg injK₁ injΛ₁ (some (.inr false))
          (fun v ↦ (v, h₂.tm.initialState, none, none)) mkStk₁ halt₁) :=
    ⟨hout₁.steps, hout₁.steps_le_m, iterate_liftStmt injK₁ injΛ₁ (some (.inr false))
      (fun s ↦ s.1) (fun s v ↦ (v, s.2)) (fun v ↦ (v, h₂.tm.initialState, none, none))
      (fun _ ↦ rfl) (fun _ _ ↦ rfl) mkStk₁ (fun _ _ ↦ rfl)
      (fun S k u ↦ funext fun
        | .inl (.inl k') => by
          by_cases hk : k' = k; · subst hk; simp [mkStk₁, injK₁]
          · dsimp only [mkStk₁, injK₁, Function.comp_apply]
            rw [Function.update_of_ne (fun h ↦ hk (Sum.inl.inj (Sum.inl.inj h))),
              Function.update_of_ne hk]
        | .inl (.inr _) | .inr () => rfl)
      (h₁.tm.m : h₁.tm.Λ → TM2.Stmt (fun k ↦ Γ' (injK₁ k)) h₁.tm.Λ h₁.tm.σ) prog (fun _ ↦ rfl)
      hout₁.steps (by exact hout₁.evals_in_steps)⟩
  have hcfg₁_end : liftCfg injK₁ injΛ₁ (some (.inr false))
      (fun v ↦ (v, h₂.tm.initialState, none, none)) mkStk₁ halt₁ =
      ⟨some (.inr false), v₀,
        Function.update (Function.update emptyStk (injK₁ h₁.tm.k₁) out₁) (.inr ()) []⟩ :=
    cfg_ext rfl rfl fun
      | .inl (.inl k) => by
        dsimp only [liftCfg, mkStk₁, halt₁, haltList, emptyStk, injK₁, Function.comp_apply]
        by_cases hk : k = h₁.tm.k₁; · subst hk; simp
        · rw [Function.update_of_ne (by simp),
            Function.update_of_ne (fun h ↦ hk (Sum.inl.inj (Sum.inl.inj h)))]; simp [hk]
      | .inl (.inr _) | .inr () => rfl
  rw [hcfg₁_end] at hp₁
  have hp_rev₁ := exists_iterate_transferStmt prog (injK₁ h₁.tm.k₁) (.inr ()) (fun h ↦ nomatch h)
    h₁.outputAlphabet (fun s ↦ s.2.2.1) (fun o ↦ (h₁.tm.initialState, h₂.tm.initialState, o, none))
    v₀ (fun _ ↦ rfl) rfl (.inr false) (some (.inr true)) (sampleOpt βΓ) sampleOpt_isSome rfl
    emptyStk (out₁ : List (Γ' (injK₁ h₁.tm.k₁))) ([] : List (Γ' (.inr ())))
  have hout₁_map : out₁.reverse.map h₁.outputAlphabet ++ [] = mid.reverse := by
    simp [out₁, ← List.map_reverse]
  rw [hout₁_map] at hp_rev₁
  have hstk_mid :
      Function.update (Function.update emptyStk (injK₁ h₁.tm.k₁) []) (.inr ()) mid.reverse =
      Function.update (Function.update emptyStk (.inr ()) mid.reverse) (injK₂ h₂.tm.k₀) [] :=
    funext fun
      | .inl (.inl k) => by
        by_cases hk : k = h₁.tm.k₁ <;> [subst hk; skip] <;>
          simp [emptyStk, injK₁, injK₂, Function.comp_apply, *]
      | .inl (.inr k) => by
        by_cases hk : k = h₂.tm.k₀ <;> [subst hk; skip] <;>
          simp [emptyStk, injK₁, injK₂, Function.comp_apply, *]
      | .inr () => by simp [injK₂]
  rw [hstk_mid] at hp_rev₁
  have hp_rev₂ := exists_iterate_transferStmt prog (.inr ()) (injK₂ h₂.tm.k₀) (fun h ↦ nomatch h)
    h₂.inputAlphabet.symm (fun s ↦ s.2.2.2)
    (fun o ↦ (h₁.tm.initialState, h₂.tm.initialState, none, o))
    v₀ (fun _ ↦ rfl) rfl (.inr true) (some (injΛ₂ h₂.tm.main)) (sampleOpt (h₂.tm.Γ h₂.tm.k₀))
    sampleOpt_isSome rfl emptyStk (mid.reverse : List (Γ' (.inr ())))
    ([] : List (Γ' (injK₂ h₂.tm.k₀)))
  have hmid_map : mid.reverse.reverse.map h₂.inputAlphabet.symm ++ [] = in₂ := by simp [in₂]
  rw [hmid_map] at hp_rev₂
  have hcfg₂_start :
      (⟨some (injΛ₂ h₂.tm.main), v₀,
        Function.update (Function.update emptyStk (.inr ()) []) (injK₂ h₂.tm.k₀) in₂⟩ :
        TM2.Cfg Γ' Λ' σ') =
      liftCfg injK₂ injΛ₂ none (fun v ↦ (h₁.tm.initialState, v, none, none)) mkStk₂ init₂ :=
    cfg_ext rfl rfl fun
      | .inl (.inl _) | .inr () => rfl
      | .inl (.inr k) => by
        dsimp only [liftCfg, mkStk₂, init₂, initList, emptyStk]
        by_cases hk : k = h₂.tm.k₀ <;> [subst hk; skip] <;> simp [injK₂, Function.comp_apply, *]
  rw [hcfg₂_start] at hp_rev₂
  have hout₂ := h₂.outputsFun (f a)
  have hp₂ : ∃ s ≤ T₂ (f a),
      (flip bind (TM2.step prog))^[s]
        (some (liftCfg injK₂ injΛ₂ none
          (fun v ↦ (h₁.tm.initialState, v, none, none)) mkStk₂ init₂)) =
        some (liftCfg injK₂ injΛ₂ none
          (fun v ↦ (h₁.tm.initialState, v, none, none)) mkStk₂ halt₂) :=
    ⟨hout₂.steps, hout₂.steps_le_m, iterate_liftStmt injK₂ injΛ₂ none
      (fun s ↦ s.2.1) (fun s v ↦ (s.1, v, s.2.2)) (fun v ↦ (h₁.tm.initialState, v, none, none))
      (fun _ ↦ rfl) (fun _ _ ↦ rfl) mkStk₂ (fun _ _ ↦ rfl)
      (fun S k u ↦ funext fun
        | .inl (.inr k') => by
          by_cases hk : k' = k; · subst hk; simp [mkStk₂, injK₂]
          · dsimp only [mkStk₂, injK₂, Function.comp_apply]
            rw [Function.update_of_ne (fun h ↦ hk (Sum.inr.inj (Sum.inl.inj h))),
              Function.update_of_ne hk]
        | .inl (.inl _) | .inr () => rfl)
      (h₂.tm.m : h₂.tm.Λ → TM2.Stmt (fun k ↦ Γ' (injK₂ k)) h₂.tm.Λ h₂.tm.σ) prog (fun _ ↦ rfl)
      hout₂.steps (by exact hout₂.evals_in_steps)⟩
  have hev_final : ∃ s ≤ T₁ a + 2 * mid.length + 2 + T₂ (f a),
      (flip bind (TM2.step prog))^[s]
        (some (liftCfg injK₁ injΛ₁ (some (.inr false))
          (fun v ↦ (v, h₂.tm.initialState, none, none)) mkStk₁ init₁)) =
        some (liftCfg injK₂ injΛ₂ none
          (fun v ↦ (h₁.tm.initialState, v, none, none)) mkStk₂ halt₂) := by
    rcases exists_iterate_trans (exists_iterate_trans (exists_iterate_trans hp₁ hp_rev₁) hp_rev₂)
      hp₂ with ⟨s, hs, hev⟩
    have hout₁_len : out₁.length = mid.length := by simp [out₁]
    have hmrev_len : mid.reverse.length = mid.length := List.length_reverse
    exact ⟨s, by omega, hev⟩
  refine @outputsInTimeOfExists K' _ _ (injK₁ h₁.tm.k₀) (injK₂ h₂.tm.k₁) Γ' instΓk₀ Λ' _
    (injΛ₁ h₁.tm.main) σ' _ v₀ prog (in₁ : List (Γ' (injK₁ h₁.tm.k₀)))
    (out₂ : List (Γ' (injK₂ h₂.tm.k₁))) (T₁ a + 2 * mid.length + 2 + T₂ (f a))
    (liftCfg injK₁ injΛ₁ (some (.inr false))
      (fun v ↦ (v, h₂.tm.initialState, none, none)) mkStk₁ init₁)
    (liftCfg injK₂ injΛ₂ none
      (fun v ↦ (h₁.tm.initialState, v, none, none)) mkStk₂ halt₂)
    ⟨rfl, rfl, by simp [liftCfg, mkStk₁, init₁, initList, injK₁], fun j hj ↦ ?_⟩
    ⟨rfl, rfl, by simp [liftCfg, mkStk₂, halt₂, haltList, injK₂], fun j hj ↦ ?_⟩ hev_final
  · rcases j with ((k | _) | ⟨⟩) <;> [skip; rfl; rfl]
    simp [liftCfg, mkStk₁, init₁, initList, show k ≠ h₁.tm.k₀ from fun h ↦ hj (h ▸ rfl)]
  · rcases j with ((_ | k) | ⟨⟩) <;> [rfl; skip; rfl]
    simp [liftCfg, mkStk₂, halt₂, haltList, show k ≠ h₂.tm.k₁ from fun h ↦ hj (h ▸ rfl)]

/-- Structural specification of the composed multi-stack machine
`TM2ComputableInParamTime.comp`: stack index type, label type, state space, and endpoint
alphabet equivalences. -/
lemma TM2ComputableInParamTime.comp_def {α β γ αΓ βΓ γΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
    {T₁ : α → ℕ} {T₂ : β → ℕ} {f : α → β} {g : β → γ}
    (h₁ : TM2ComputableInParamTime ea eb T₁ f) (h₂ : TM2ComputableInParamTime eb ec T₂ g) :
    (h₁.comp h₂).tm.K = ((h₁.tm.K ⊕ h₂.tm.K) ⊕ Unit) ∧
      (h₁.comp h₂).tm.Λ = ((h₁.tm.Λ ⊕ h₂.tm.Λ) ⊕ Bool) ∧
      (h₁.comp h₂).tm.σ = (h₁.tm.σ × h₂.tm.σ × Option βΓ × Option (h₂.tm.Γ h₂.tm.k₀)) ∧
      HEq (h₁.comp h₂).inputAlphabet h₁.inputAlphabet ∧
      HEq (h₁.comp h₂).outputAlphabet h₂.outputAlphabet :=
  ⟨rfl, rfl, rfl, HEq.rfl, HEq.rfl⟩

private abbrev ParamProdK (K₁ K₂ : Type) := (K₁ ⊕ K₂) ⊕ Fin 6

private abbrev ParamProdΛ (Λ₁ Λ₂ : Type) := (Λ₁ ⊕ Λ₂) ⊕ Fin 7

private abbrev paramProdΓ {K₁ K₂ : Type} (Γ₁ : K₁ → Type) (Γ₂ : K₂ → Type)
    (αΓ βΓ γΓ : Type) : ParamProdK K₁ K₂ → Type
  | .inl (.inl k) => Γ₁ k
  | .inl (.inr k) => Γ₂ k
  | .inr 0 | .inr 1 | .inr 2 => αΓ
  | .inr 3 => βΓ
  | .inr 4 => γΓ
  | .inr 5 => βΓ ⊕ γΓ

private abbrev ParamProdScratch (αΓ Γ₁₀ Γ₂₀ βΓ γΓ : Type) :=
  Option (αΓ ⊕ Γ₁₀ ⊕ Γ₂₀ ⊕ βΓ ⊕ γΓ ⊕ (βΓ ⊕ γΓ))

/-- Cartesian pairing of instance-dependent multi-stack machines: if `h₁` computes `f₁` in time
`T₁` and `h₂` computes `f₂` in time `T₂` over finite target alphabets `βΓ` and `γΓ`, then
`h₁.prodMk h₂` computes `fun a ↦ (f₁ a, f₂ a)` under `encodeProdList eb ec` in time
`fun a ↦ 3 * (ea a).length + 7 + T₁ a + T₂ a + 2 * (eb (f₁ a)).length + 2 * (ec (f₂ a)).length`.
-/
noncomputable def TM2ComputableInParamTime.prodMk {α β γ αΓ βΓ γΓ : Type}
    [Fintype βΓ] [Fintype γΓ] {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
    {T₁ T₂ : α → ℕ} {f₁ : α → β} {f₂ : α → γ}
    (h₁ : TM2ComputableInParamTime ea eb T₁ f₁) (h₂ : TM2ComputableInParamTime ea ec T₂ f₂) :
    TM2ComputableInParamTime ea (encodeProdList eb ec)
      (fun a ↦ 3 * (ea a).length + 7 + T₁ a + T₂ a +
        2 * (eb (f₁ a)).length + 2 * (ec (f₂ a)).length)
      (fun a ↦ (f₁ a, f₂ a)) := by
  let _ := h₁.tm.kDecidableEq; let _ := h₂.tm.kDecidableEq
  let _ := h₁.tm.kFin; let _ := h₂.tm.kFin; let _ := h₁.tm.ΛFin; let _ := h₂.tm.ΛFin
  let _ := h₁.tm.σFin; let _ := h₂.tm.σFin; let _ := h₁.tm.Γk₀Fin; let _ := h₂.tm.Γk₀Fin
  let _ : Fintype αΓ := Fintype.ofEquiv _ h₁.inputAlphabet
  let K' := ParamProdK h₁.tm.K h₂.tm.K; let Γ' := paramProdΓ h₁.tm.Γ h₂.tm.Γ αΓ βΓ γΓ
  let Λ' := ParamProdΛ h₁.tm.Λ h₂.tm.Λ
  let Scratch := ParamProdScratch αΓ (h₁.tm.Γ h₁.tm.k₀) (h₂.tm.Γ h₂.tm.k₀) βΓ γΓ
  let σ' := h₁.tm.σ × h₂.tm.σ × Scratch
  let v₀ : σ' := (h₁.tm.initialState, h₂.tm.initialState, none)
  let mkScr : Scratch → σ' := fun x ↦ (h₁.tm.initialState, h₂.tm.initialState, x)
  let injK₁ : h₁.tm.K → K' := Sum.inl ∘ Sum.inl; let injK₂ : h₂.tm.K → K' := Sum.inl ∘ Sum.inr
  let injΛ₁ : h₁.tm.Λ → Λ' := Sum.inl ∘ Sum.inl; let injΛ₂ : h₂.tm.Λ → Λ' := Sum.inl ∘ Sum.inr
  let prog : Λ' → TM2.Stmt Γ' Λ' σ' := fun
    | .inr 0 =>
      match sampleOpt αΓ with
      | none => .goto (fun _ ↦ .inr 1)
      | some d =>
        .pop (.inr 0) (fun _ o ↦ mkScr (o.map Sum.inl))
          (.branch (fun s ↦ match s.2.2 with | some (.inl _) => true | _ => false)
            (.push (.inr 1) (fun s ↦ match s.2.2 with | some (.inl a) => a | _ => d)
              (.push (.inr 2) (fun s ↦ match s.2.2 with | some (.inl a) => a | _ => d)
                (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 0))))
            (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 1)))
    | .inr 1 =>
      transferStmt (.inr 1) (injK₁ h₁.tm.k₀) h₁.inputAlphabet.symm
        (fun s ↦ match s.2.2 with | some (.inr (.inl x)) => some x | _ => none)
        (fun o ↦ mkScr (o.map (Sum.inr ∘ Sum.inl))) v₀
        (.inr 1) (some (injΛ₁ h₁.tm.main)) (sampleOpt (h₁.tm.Γ h₁.tm.k₀))
    | .inl (.inl l) =>
      liftStmt injK₁ injΛ₁ (some (.inr 2)) (fun s ↦ s.1) (fun s v ↦ (v, s.2)) (h₁.tm.m l)
    | .inr 2 =>
      transferStmt (injK₁ h₁.tm.k₁) (.inr 3) h₁.outputAlphabet
        (fun s ↦ match s.2.2 with | some (.inr (.inr (.inr (.inl b)))) => some b | _ => none)
        (fun o ↦ mkScr (o.map fun b ↦ .inr (.inr (.inr (.inl b))))) v₀
        (.inr 2) (some (.inr 3)) (sampleOpt βΓ)
    | .inr 3 =>
      transferStmt (.inr 2) (injK₂ h₂.tm.k₀) h₂.inputAlphabet.symm
        (fun s ↦ match s.2.2 with | some (.inr (.inr (.inl x))) => some x | _ => none)
        (fun o ↦ mkScr (o.map fun x ↦ .inr (.inr (.inl x)))) v₀
        (.inr 3) (some (injΛ₂ h₂.tm.main)) (sampleOpt (h₂.tm.Γ h₂.tm.k₀))
    | .inl (.inr l) =>
      liftStmt injK₂ injΛ₂ (some (.inr 4))
        (fun s ↦ s.2.1) (fun s v ↦ (s.1, v, s.2.2)) (h₂.tm.m l)
    | .inr 4 =>
      transferStmt (injK₂ h₂.tm.k₁) (.inr 4) h₂.outputAlphabet
        (fun s ↦ match s.2.2 with
          | some (.inr (.inr (.inr (.inr (.inl c))))) => some c | _ => none)
        (fun o ↦ mkScr (o.map fun c ↦ .inr (.inr (.inr (.inr (.inl c)))))) v₀
        (.inr 4) (some (.inr 5)) (sampleOpt γΓ)
    | .inr 5 =>
      transferStmt (.inr 4) (.inr 5) Sum.inr
        (fun s ↦ match s.2.2 with
          | some (.inr (.inr (.inr (.inr (.inr u))))) => some u | _ => none)
        (fun o ↦ mkScr (o.map fun u ↦ .inr (.inr (.inr (.inr (.inr u)))))) v₀
        (.inr 5) (some (.inr 6)) (sampleOpt (βΓ ⊕ γΓ))
    | .inr 6 =>
      transferStmt (.inr 3) (.inr 5) Sum.inl
        (fun s ↦ match s.2.2 with
          | some (.inr (.inr (.inr (.inr (.inr u))))) => some u | _ => none)
        (fun o ↦ mkScr (o.map fun u ↦ .inr (.inr (.inr (.inr (.inr u)))))) v₀
        (.inr 6) none (sampleOpt (βΓ ⊕ γΓ))
  refine
    { tm := { K := K', k₀ := .inr 0, k₁ := .inr 5, Γ := Γ', Λ := Λ', main := .inr 0,
              σ := σ', initialState := v₀, Γk₀Fin := inferInstanceAs (Fintype αΓ), m := prog }
      inputAlphabet := Equiv.refl αΓ, outputAlphabet := Equiv.refl (βΓ ⊕ γΓ)
      outputsFun := fun a ↦ ?_ }
  let L := ea a; let y₁ := eb (f₁ a); let y₂ := ec (f₂ a)
  let in₁ := L.map h₁.inputAlphabet.invFun; let out₁ := y₁.map h₁.outputAlphabet.invFun
  let in₂ := L.map h₂.inputAlphabet.invFun; let out₂ := y₂.map h₂.outputAlphabet.invFun
  let emptyStk : ∀ k', List (Γ' k') := fun _ ↦ []
  let init₁ : TM2.Cfg h₁.tm.Γ h₁.tm.Λ h₁.tm.σ := initList h₁.tm in₁
  let halt₁ : TM2.Cfg h₁.tm.Γ h₁.tm.Λ h₁.tm.σ := haltList h₁.tm out₁
  let init₂ : TM2.Cfg h₂.tm.Γ h₂.tm.Λ h₂.tm.σ := initList h₂.tm in₂
  let halt₂ : TM2.Cfg h₂.tm.Γ h₂.tm.Λ h₂.tm.σ := haltList h₂.tm out₂
  let instΓ0 : Fintype (Γ' (.inr 0)) := inferInstanceAs (Fintype αΓ)
  have hmap_in : List.map (Equiv.refl αΓ).invFun (ea a) = L := List.map_id L
  have hmap_out : List.map (Equiv.refl (βΓ ⊕ γΓ)).invFun (encodeProdList eb ec (f₁ a, f₂ a)) =
      y₁.map Sum.inl ++ y₂.map Sum.inr := by rw [encodeProdList_apply]; exact List.map_id _
  rw [hmap_in, hmap_out]
  have hp0 : ∃ s ≤ L.length + 1,
      (flip bind (TM2.step prog))^[s]
        (some ⟨some (.inr 0), v₀, Function.update emptyStk (.inr 0) (L : List (Γ' (.inr 0)))⟩) =
        some ⟨some (.inr 1), v₀,
          Function.update (Function.update emptyStk (.inr 2) (L.reverse : List (Γ' (.inr 2))))
            (.inr 1) (L.reverse : List (Γ' (.inr 1)))⟩ := by
    rcases ha : sampleOpt αΓ with _ | d
    · cases hL : L with
      | nil =>
        refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
        change some (TM2.stepAux (prog (.inr 0)) v₀ _) = _
        simp only [prog, ha, TM2.stepAux]
        exact congrArg some (cfg_ext rfl rfl fun j ↦ by
          rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> rfl)])
      | cons x _ => have h := sampleOpt_isSome x; rw [ha] at h; cases h
    · have hdup : ∀ (u r₁ r₂ : List αΓ), ∃ s ≤ u.length + 1,
          (flip bind (TM2.step prog))^[s]
            (some ⟨some (.inr 0), v₀,
              Function.update (Function.update (Function.update emptyStk (.inr 0) u) (.inr 2) r₂)
                (.inr 1) r₁⟩) =
            some ⟨some (.inr 1), v₀,
              Function.update (Function.update emptyStk (.inr 2) (u.reverse ++ r₂))
                (.inr 1) (u.reverse ++ r₁)⟩ := by
        intro u; induction u with
        | nil =>
          intro r₁ r₂; refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
          change some (TM2.stepAux (prog (.inr 0)) v₀ _) = _
          simp only [prog, ha, TM2.stepAux, mkScr, v₀]
          exact congrArg some (cfg_ext rfl rfl fun j ↦ by
            rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> rfl)])
        | cons x xs ih =>
          intro r₁ r₂
          rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.append_assoc,
            List.singleton_append, List.append_assoc, List.singleton_append]
          refine exists_iterate_step ?_ (ih (x :: r₁) (x :: r₂))
          change some (TM2.stepAux (prog (.inr 0)) v₀ _) = _
          simp only [prog, ha, TM2.stepAux, mkScr, v₀]
          exact congrArg some (cfg_ext rfl rfl fun j ↦ by
            rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> rfl)])
      have h0eq : Function.update emptyStk (.inr 0) (L : List (Γ' (.inr 0))) =
          Function.update (Function.update (Function.update emptyStk (.inr 0) L) (.inr 2) [])
            (.inr 1) [] :=
        funext fun j ↦ by rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> rfl)]
      rw [h0eq]; simpa only [List.append_nil] using hdup L [] []
  let base₂ := Function.update emptyStk (.inr 2) (L.reverse : List (Γ' (.inr 2)))
  have hp0_eq : Function.update base₂ (.inr 1) (L.reverse : List (Γ' (.inr 1))) =
      Function.update (Function.update base₂ (.inr 1) (L.reverse : List (Γ' (.inr 1))))
        (injK₁ h₁.tm.k₀) [] := funext fun
    | .inl (.inl k) => by by_cases hk : k = h₁.tm.k₀ <;> [subst hk; skip] <;>
        simp [base₂, emptyStk, injK₁, *]
    | .inl (.inr _) => rfl
    | .inr j => by fin_cases j <;> rfl
  rw [hp0_eq] at hp0
  have hp1 := exists_iterate_transferStmt prog (.inr 1) (injK₁ h₁.tm.k₀) (fun h ↦ nomatch h)
    h₁.inputAlphabet.symm
    (fun s ↦ match s.2.2 with | some (.inr (.inl x)) => some x | _ => none)
    (fun o ↦ mkScr (o.map (Sum.inr ∘ Sum.inl))) v₀ (fun _ ↦ rfl) rfl
    (.inr 1) (some (injΛ₁ h₁.tm.main)) (sampleOpt (h₁.tm.Γ h₁.tm.k₀)) sampleOpt_isSome rfl
    base₂ (L.reverse : List (Γ' (.inr 1))) ([] : List (Γ' (injK₁ h₁.tm.k₀)))
  have hin₁_eq : L.reverse.reverse.map h₁.inputAlphabet.symm ++ [] = in₁ := by simp [in₁]
  rw [hin₁_eq, List.length_reverse] at hp1
  let mkStk₁ : (∀ k, List (h₁.tm.Γ k)) → ∀ k', List (Γ' k') := fun S ↦ fun
    | .inl (.inl k) => S k
    | .inr 2 => L.reverse
    | .inl (.inr _) | .inr 0 | .inr 1 | .inr 3 | .inr 4 | .inr 5 => []
  have hcfg₁_in :
      (⟨some (injΛ₁ h₁.tm.main), v₀,
        Function.update (Function.update base₂ (.inr 1) []) (injK₁ h₁.tm.k₀) in₁⟩ :
        TM2.Cfg Γ' Λ' σ') =
      liftCfg injK₁ injΛ₁ (some (.inr 2)) (fun v ↦ (v, h₂.tm.initialState, none)) mkStk₁ init₁ :=
    cfg_ext rfl rfl fun
      | .inl (.inl k) => by
        dsimp only [liftCfg, mkStk₁, init₁, initList, base₂, emptyStk, injK₁, Function.comp_apply]
        by_cases hk : k = h₁.tm.k₀ <;> [subst hk; skip] <;> simp [*]
      | .inl (.inr _) => rfl
      | .inr j => by fin_cases j <;> rfl
  rw [hcfg₁_in] at hp1
  have hout₁ := h₁.outputsFun a
  have hp2 : ∃ s ≤ T₁ a,
      (flip bind (TM2.step prog))^[s]
        (some (liftCfg injK₁ injΛ₁ (some (.inr 2))
          (fun v ↦ (v, h₂.tm.initialState, none)) mkStk₁ init₁)) =
        some (liftCfg injK₁ injΛ₁ (some (.inr 2))
          (fun v ↦ (v, h₂.tm.initialState, none)) mkStk₁ halt₁) :=
    ⟨hout₁.steps, hout₁.steps_le_m, iterate_liftStmt injK₁ injΛ₁ (some (.inr 2))
      (fun s ↦ s.1) (fun s v ↦ (v, s.2)) (fun v ↦ (v, h₂.tm.initialState, none))
      (fun _ ↦ rfl) (fun _ _ ↦ rfl) mkStk₁ (fun _ _ ↦ rfl)
      (fun S k u ↦ funext fun
        | .inl (.inl k') => by
          by_cases hk : k' = k; · subst hk; simp [mkStk₁, injK₁]
          · dsimp only [mkStk₁, injK₁, Function.comp_apply]
            rw [Function.update_of_ne (fun h ↦ hk (Sum.inl.inj (Sum.inl.inj h))),
              Function.update_of_ne hk]
        | .inl (.inr _) => rfl
        | .inr j => by fin_cases j <;> rfl)
      (h₁.tm.m : h₁.tm.Λ → TM2.Stmt (fun k ↦ Γ' (injK₁ k)) h₁.tm.Λ h₁.tm.σ) prog (fun _ ↦ rfl)
      hout₁.steps (by exact hout₁.evals_in_steps)⟩
  have hcfg₁_out : liftCfg injK₁ injΛ₁ (some (.inr 2))
      (fun v ↦ (v, h₂.tm.initialState, none)) mkStk₁ halt₁ =
      ⟨some (.inr 2), v₀,
        Function.update (Function.update base₂ (injK₁ h₁.tm.k₁) out₁) (.inr 3) []⟩ :=
    cfg_ext rfl rfl fun
      | .inl (.inl k) => by
        dsimp only [liftCfg, mkStk₁, halt₁, haltList, base₂, emptyStk, injK₁, Function.comp_apply]
        by_cases hk : k = h₁.tm.k₁; · subst hk; simp
        · rw [Function.update_of_ne (by simp),
            Function.update_of_ne (fun h ↦ hk (Sum.inl.inj (Sum.inl.inj h)))]; simp [hk]
      | .inl (.inr _) => rfl
      | .inr j => by fin_cases j <;> rfl
  rw [hcfg₁_out] at hp2
  have hp3 := exists_iterate_transferStmt prog (injK₁ h₁.tm.k₁) (.inr 3) (fun h ↦ nomatch h)
    h₁.outputAlphabet
    (fun s ↦ match s.2.2 with | some (.inr (.inr (.inr (.inl b)))) => some b | _ => none)
    (fun o ↦ mkScr (o.map fun b ↦ .inr (.inr (.inr (.inl b))))) v₀ (fun _ ↦ rfl) rfl
    (.inr 2) (some (.inr 3)) (sampleOpt βΓ) sampleOpt_isSome rfl
    base₂ (out₁ : List (Γ' (injK₁ h₁.tm.k₁))) ([] : List (Γ' (.inr 3)))
  have hy₁_eq : out₁.reverse.map h₁.outputAlphabet ++ [] = y₁.reverse := by
    simp [out₁, ← List.map_reverse]
  rw [hy₁_eq] at hp3
  let baseOut₁ := Function.update emptyStk (.inr 3) (y₁.reverse : List (Γ' (.inr 3)))
  have hstk_34 :
      Function.update (Function.update base₂ (injK₁ h₁.tm.k₁) []) (.inr 3) y₁.reverse =
      Function.update (Function.update baseOut₁ (.inr 2) (L.reverse : List (Γ' (.inr 2))))
        (injK₂ h₂.tm.k₀) [] := funext fun
    | .inl (.inl k) => by
      by_cases hk : k = h₁.tm.k₁ <;> [subst hk; skip] <;>
        simp [base₂, baseOut₁, emptyStk, injK₁, injK₂, *]
    | .inl (.inr k) => by
      by_cases hk : k = h₂.tm.k₀ <;> [subst hk; skip] <;>
        simp [base₂, baseOut₁, emptyStk, injK₁, injK₂, *]
    | .inr j => by fin_cases j <;> rfl
  rw [hstk_34] at hp3
  have hp4 := exists_iterate_transferStmt prog (.inr 2) (injK₂ h₂.tm.k₀) (fun h ↦ nomatch h)
    h₂.inputAlphabet.symm
    (fun s ↦ match s.2.2 with | some (.inr (.inr (.inl x))) => some x | _ => none)
    (fun o ↦ mkScr (o.map fun x ↦ .inr (.inr (.inl x)))) v₀ (fun _ ↦ rfl) rfl
    (.inr 3) (some (injΛ₂ h₂.tm.main)) (sampleOpt (h₂.tm.Γ h₂.tm.k₀)) sampleOpt_isSome rfl
    baseOut₁ (L.reverse : List (Γ' (.inr 2))) ([] : List (Γ' (injK₂ h₂.tm.k₀)))
  have hin₂_eq : L.reverse.reverse.map h₂.inputAlphabet.symm ++ [] = in₂ := by simp [in₂]
  rw [hin₂_eq, List.length_reverse] at hp4
  let mkStk₂ : (∀ k, List (h₂.tm.Γ k)) → ∀ k', List (Γ' k') := fun S ↦ fun
    | .inl (.inr k) => S k
    | .inr 3 => y₁.reverse
    | .inl (.inl _) | .inr 0 | .inr 1 | .inr 2 | .inr 4 | .inr 5 => []
  have hcfg₂_in :
      (⟨some (injΛ₂ h₂.tm.main), v₀,
        Function.update (Function.update baseOut₁ (.inr 2) []) (injK₂ h₂.tm.k₀) in₂⟩ :
        TM2.Cfg Γ' Λ' σ') =
      liftCfg injK₂ injΛ₂ (some (.inr 4)) (fun v ↦ (h₁.tm.initialState, v, none)) mkStk₂ init₂ :=
    cfg_ext rfl rfl fun
      | .inl (.inl _) => rfl
      | .inl (.inr k) => by
        dsimp only [liftCfg, mkStk₂, init₂, initList, baseOut₁, emptyStk, injK₂,
          Function.comp_apply]
        by_cases hk : k = h₂.tm.k₀ <;> [subst hk; skip] <;> simp [*]
      | .inr j => by fin_cases j <;> rfl
  rw [hcfg₂_in] at hp4
  have hout₂ := h₂.outputsFun a
  have hp5 : ∃ s ≤ T₂ a,
      (flip bind (TM2.step prog))^[s]
        (some (liftCfg injK₂ injΛ₂ (some (.inr 4))
          (fun v ↦ (h₁.tm.initialState, v, none)) mkStk₂ init₂)) =
        some (liftCfg injK₂ injΛ₂ (some (.inr 4))
          (fun v ↦ (h₁.tm.initialState, v, none)) mkStk₂ halt₂) :=
    ⟨hout₂.steps, hout₂.steps_le_m, iterate_liftStmt injK₂ injΛ₂ (some (.inr 4))
      (fun s ↦ s.2.1) (fun s v ↦ (s.1, v, s.2.2)) (fun v ↦ (h₁.tm.initialState, v, none))
      (fun _ ↦ rfl) (fun _ _ ↦ rfl) mkStk₂ (fun _ _ ↦ rfl)
      (fun S k u ↦ funext fun
        | .inl (.inl _) => rfl
        | .inl (.inr k') => by
          by_cases hk : k' = k; · subst hk; simp [mkStk₂, injK₂]
          · dsimp only [mkStk₂, injK₂, Function.comp_apply]
            rw [Function.update_of_ne (fun h ↦ hk (Sum.inr.inj (Sum.inl.inj h))),
              Function.update_of_ne hk]
        | .inr j => by fin_cases j <;> rfl)
      (h₂.tm.m : h₂.tm.Λ → TM2.Stmt (fun k ↦ Γ' (injK₂ k)) h₂.tm.Λ h₂.tm.σ) prog (fun _ ↦ rfl)
      hout₂.steps (by exact hout₂.evals_in_steps)⟩
  have hcfg₂_out : liftCfg injK₂ injΛ₂ (some (.inr 4))
      (fun v ↦ (h₁.tm.initialState, v, none)) mkStk₂ halt₂ =
      ⟨some (.inr 4), v₀,
        Function.update (Function.update baseOut₁ (injK₂ h₂.tm.k₁) out₂) (.inr 4) []⟩ :=
    cfg_ext rfl rfl fun
      | .inl (.inl _) => rfl
      | .inl (.inr k) => by
        dsimp only [liftCfg, mkStk₂, halt₂, haltList, baseOut₁, emptyStk, injK₂,
          Function.comp_apply]
        by_cases hk : k = h₂.tm.k₁; · subst hk; simp
        · rw [Function.update_of_ne (by simp),
            Function.update_of_ne (fun h ↦ hk (Sum.inr.inj (Sum.inl.inj h)))]; simp [hk]
      | .inr j => by fin_cases j <;> rfl
  rw [hcfg₂_out] at hp5
  have hp6 := exists_iterate_transferStmt prog (injK₂ h₂.tm.k₁) (.inr 4) (fun h ↦ nomatch h)
    h₂.outputAlphabet
    (fun s ↦ match s.2.2 with | some (.inr (.inr (.inr (.inr (.inl c))))) => some c | _ => none)
    (fun o ↦ mkScr (o.map fun c ↦ .inr (.inr (.inr (.inr (.inl c)))))) v₀ (fun _ ↦ rfl) rfl
    (.inr 4) (some (.inr 5)) (sampleOpt γΓ) sampleOpt_isSome rfl
    baseOut₁ (out₂ : List (Γ' (injK₂ h₂.tm.k₁))) ([] : List (Γ' (.inr 4)))
  have hy₂_eq : out₂.reverse.map h₂.outputAlphabet ++ [] = y₂.reverse := by
    simp [out₂, ← List.map_reverse]
  rw [hy₂_eq] at hp6
  have hstk_67 :
      Function.update (Function.update baseOut₁ (injK₂ h₂.tm.k₁) []) (.inr 4) y₂.reverse =
      Function.update (Function.update baseOut₁ (.inr 4) (y₂.reverse : List (Γ' (.inr 4))))
        (.inr 5) [] := funext fun
    | .inl (.inl _) => rfl
    | .inl (.inr k) => by
      by_cases hk : k = h₂.tm.k₁ <;> [subst hk; skip] <;> simp [baseOut₁, emptyStk, injK₂, *]
    | .inr j => by fin_cases j <;> rfl
  rw [hstk_67] at hp6
  have hp7 := exists_iterate_transferStmt prog (.inr 4) (.inr 5) (fun h ↦ by cases h) Sum.inr
    (fun s ↦ match s.2.2 with | some (.inr (.inr (.inr (.inr (.inr u))))) => some u | _ => none)
    (fun o ↦ mkScr (o.map fun u ↦ .inr (.inr (.inr (.inr (.inr u)))))) v₀ (fun _ ↦ rfl) rfl
    (.inr 5) (some (.inr 6)) (sampleOpt (βΓ ⊕ γΓ)) sampleOpt_isSome rfl
    baseOut₁ (y₂.reverse : List (Γ' (.inr 4))) ([] : List (Γ' (.inr 5)))
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at hp7
  have hstk_78 : Function.update (Function.update baseOut₁ (.inr 4) []) (.inr 5) (y₂.map Sum.inr) =
      Function.update (Function.update emptyStk (.inr 3) (y₁.reverse : List (Γ' (.inr 3))))
        (.inr 5) (y₂.map Sum.inr) :=
    funext fun j ↦ by rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> rfl)]
  rw [hstk_78] at hp7
  have hp8 := exists_iterate_transferStmt prog (.inr 3) (.inr 5) (fun h ↦ by cases h) Sum.inl
    (fun s ↦ match s.2.2 with | some (.inr (.inr (.inr (.inr (.inr u))))) => some u | _ => none)
    (fun o ↦ mkScr (o.map fun u ↦ .inr (.inr (.inr (.inr (.inr u)))))) v₀ (fun _ ↦ rfl) rfl
    (.inr 6) none (sampleOpt (βΓ ⊕ γΓ)) sampleOpt_isSome rfl
    emptyStk (y₁.reverse : List (Γ' (.inr 3))) (y₂.map Sum.inr : List (Γ' (.inr 5)))
  rw [List.reverse_reverse, List.length_reverse] at hp8
  have hstk_end : Function.update (Function.update emptyStk (.inr 3) []) (.inr 5)
      (y₁.map Sum.inl ++ y₂.map Sum.inr) =
      Function.update emptyStk (.inr 5) (y₁.map Sum.inl ++ y₂.map Sum.inr) :=
    funext fun j ↦ by rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> rfl)]
  rw [hstk_end] at hp8
  have hev_final : ∃ s ≤ 3 * L.length + 7 + T₁ a + T₂ a + 2 * y₁.length + 2 * y₂.length,
      (flip bind (TM2.step prog))^[s]
        (some ⟨some (.inr 0), v₀, Function.update emptyStk (.inr 0) L⟩) =
        some ⟨none, v₀, Function.update emptyStk (.inr 5) (y₁.map Sum.inl ++ y₂.map Sum.inr)⟩ := by
    have h02 := exists_iterate_trans (exists_iterate_trans hp0 hp1) hp2
    have h35 := exists_iterate_trans (exists_iterate_trans hp3 hp4) hp5
    have h68 := exists_iterate_trans (exists_iterate_trans hp6 hp7) hp8
    rcases exists_iterate_trans (exists_iterate_trans h02 h35) h68 with ⟨s, hs, hev⟩
    have hout₁_len : out₁.length = y₁.length := by simp [out₁]
    have hout₂_len : out₂.length = y₂.length := by simp [out₂]
    exact ⟨s, by omega, hev⟩
  refine @outputsInTimeOfExists K' _ _ (.inr 0) (.inr 5) Γ' instΓ0 Λ' _ (.inr 0) σ' _ v₀ prog
    (L : List (Γ' (.inr 0))) (y₁.map Sum.inl ++ y₂.map Sum.inr : List (Γ' (.inr 5)))
    (3 * L.length + 7 + T₁ a + T₂ a + 2 * y₁.length + 2 * y₂.length)
    ⟨some (.inr 0), v₀, Function.update emptyStk (.inr 0) L⟩
    ⟨none, v₀, Function.update emptyStk (.inr 5) (y₁.map Sum.inl ++ y₂.map Sum.inr)⟩
    ⟨rfl, rfl, rfl, fun j hj ↦ ?_⟩ ⟨rfl, rfl, rfl, fun j hj ↦ ?_⟩ hev_final
  · rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> first | exact (hj rfl).elim | rfl)]
  · rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> first | exact (hj rfl).elim | rfl)]

/-- Structural specification of the paired multi-stack machine
`TM2ComputableInParamTime.prodMk`: stack index type, label type, state space, and endpoint
alphabet equivalences. -/
lemma TM2ComputableInParamTime.prodMk_def {α β γ αΓ βΓ γΓ : Type}
    [Fintype βΓ] [Fintype γΓ] {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
    {T₁ T₂ : α → ℕ} {f₁ : α → β} {f₂ : α → γ}
    (h₁ : TM2ComputableInParamTime ea eb T₁ f₁) (h₂ : TM2ComputableInParamTime ea ec T₂ f₂) :
    (h₁.prodMk h₂).tm.K = ((h₁.tm.K ⊕ h₂.tm.K) ⊕ Fin 6) ∧
      (h₁.prodMk h₂).tm.Λ = ((h₁.tm.Λ ⊕ h₂.tm.Λ) ⊕ Fin 7) ∧
      (h₁.prodMk h₂).tm.σ = (h₁.tm.σ × h₂.tm.σ ×
        Option (αΓ ⊕ h₁.tm.Γ h₁.tm.k₀ ⊕ h₂.tm.Γ h₂.tm.k₀ ⊕ βΓ ⊕ γΓ ⊕ (βΓ ⊕ γΓ))) ∧
      HEq (h₁.prodMk h₂).inputAlphabet (Equiv.refl αΓ) ∧
      HEq (h₁.prodMk h₂).outputAlphabet (Equiv.refl (βΓ ⊕ γΓ)) :=
  ⟨rfl, rfl, rfl, HEq.rfl, HEq.rfl⟩

end Turing

namespace Computability

open Turing

/-- Canonical encoding of parameterized instances `(a, k) : α × ℕ`, pairing `ea a` with the binary
encoding `encodeBinaryNat k` via `encodeProdList`. -/
def encodeParam {α αΓ : Type} (ea : α → List αΓ) : α × ℕ → List (αΓ ⊕ Bool) :=
  encodeProdList ea encodeBinaryNat

/-- Definitional unfolding of `Computability.encodeParam`. -/
lemma encodeParam_def {α αΓ : Type} (ea : α → List αΓ) :
    encodeParam ea = encodeProdList ea encodeBinaryNat := by rfl

/-- Evaluation of `Computability.encodeParam` on a pair `(a, k)`. -/
@[simp, grind =]
lemma encodeParam_apply {α αΓ : Type} (ea : α → List αΓ) (a : α) (k : ℕ) :
    encodeParam ea (a, k) = (ea a).map Sum.inl ++ (encodeBinaryNat k).map Sum.inr := by rfl

/-- Length formula for `Computability.encodeParam`. -/
@[simp, grind =]
lemma length_encodeParam {α αΓ : Type} (ea : α → List αΓ) (p : α × ℕ) :
    (encodeParam ea p).length = (ea p.1).length + (encodeBinaryNat p.2).length :=
  length_encodeProdList ea encodeBinaryNat p

/-- Injectivity of `Computability.encodeParam` whenever the instance encoding `ea` is injective. -/
theorem encodeParam_injective {α αΓ : Type} {ea : α → List αΓ}
    (hea : Function.Injective ea) : Function.Injective (encodeParam ea) := by
  rintro ⟨a₁, k₁⟩ ⟨a₂, k₂⟩ h
  have h1 := congrArg (List.filterMap Sum.getLeft?) h
  have h2 := congrArg (List.filterMap Sum.getRight?) h
  simp only [encodeParam_apply, List.filterMap_append, List.filterMap_map, Function.comp_def,
    Sum.getLeft?_inl, Sum.getLeft?_inr, Sum.getRight?_inl, Sum.getRight?_inr,
    List.filterMap_some, List.filterMap_none, List.append_nil, List.nil_append] at h1 h2
  exact Prod.ext (hea h1) (encodeBinaryNat_injective h2)

private lemma poly_eval_le_eval_one_mul_pow (p : Polynomial ℕ) (n : ℕ) :
    p.eval n ≤ p.eval 1 * (n + 1) ^ p.natDegree := by
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum, Polynomial.sum_def, Polynomial.sum_def,
    Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  simp only [one_pow, mul_one]
  exact Nat.mul_le_mul_left _ <| (Nat.pow_le_pow_left (Nat.le_succ n) i).trans
    (Nat.pow_le_pow_right (Nat.succ_pos n) (Polynomial.le_natDegree_of_mem_supp i hi))

private lemma computable_add {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable (fun n ↦ f n + g n) := Primrec.nat_add.to_comp.comp hf hg

private lemma computable_mul {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable (fun n ↦ f n * g n) := Primrec.nat_mul.to_comp.comp hf hg

private lemma computable_pow_const {f : ℕ → ℕ} (hf : Computable f) (c : ℕ) :
    Computable (fun n ↦ f n ^ c) := by
  induction c with
  | zero => simpa only [pow_zero] using Computable.const 1
  | succ c ih => simpa only [pow_succ] using computable_mul ih hf

private lemma computable_max_pair : Computable (fun p : ℕ × ℕ ↦ max p.1 p.2) := by
  rw [show (fun p : ℕ × ℕ ↦ max p.1 p.2) = fun p ↦ p.1 + (p.2 - p.1) by funext ⟨a, b⟩; omega]
  exact Primrec.nat_add.to_comp.comp Computable.fst
    (Primrec.nat_sub.to_comp.comp Computable.snd Computable.fst)

private def prefixMax (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | n + 1 => max (prefixMax f n) (f (n + 1))

private lemma le_prefixMax (f : ℕ → ℕ) {i k : ℕ} (hik : i ≤ k) : f i ≤ prefixMax f k := by
  induction k with
  | zero => obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hik; exact le_rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hik with rfl | hlt
    · exact le_max_right _ _
    · exact (ih (Nat.lt_succ_iff.mp hlt)).trans (le_max_left _ _)

private lemma computable_prefixMax {f : ℕ → ℕ} (hf : Computable f) :
    Computable (prefixMax f) := by
  have hstep : Computable₂ (fun (_ : ℕ) (p : ℕ × ℕ) ↦ max p.2 (f (p.1 + 1))) :=
    computable_max_pair.comp (Computable.pair (Computable.snd.comp Computable.snd)
      (hf.comp (Primrec.succ.to_comp.comp (Computable.fst.comp Computable.snd))))
  refine (Computable.nat_rec Computable.id (Computable.const (f 0)) hstep).of_eq fun n ↦ ?_
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun x ↦ max x (f (n + 1))) ih

/-- Fixed-parameter tractable function computability relative to encodings `(ea, eb)` and
parameterization `κ : α → ℕ`: `f : α → β` is computable in FPT time if there exist a computable
function `g : ℕ → ℕ`, a constant `c : ℕ`, and a multi-stack machine computing `f` in time
`g (κ a) * ((ea a).length + 1) ^ c`. -/
def ComputableInFPTTime {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (κ : α → ℕ) (f : α → β) : Prop :=
  ∃ (g : ℕ → ℕ) (c : ℕ), Computable g ∧
    Nonempty (TM2ComputableInParamTime ea eb (fun a ↦ g (κ a) * ((ea a).length + 1) ^ c) f)

/-- Definitional unfolding of `Computability.ComputableInFPTTime`. -/
lemma computableInFPTTime_def {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (κ : α → ℕ) (f : α → β) :
    ComputableInFPTTime ea eb κ f =
      (∃ (g : ℕ → ℕ) (c : ℕ), Computable g ∧
        Nonempty (TM2ComputableInParamTime ea eb
          (fun a ↦ g (κ a) * ((ea a).length + 1) ^ c) f)) := by rfl

/-- Equivalence characterization of `Computability.ComputableInFPTTime`. -/
@[simp, grind =]
lemma computableInFPTTime_iff {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {κ : α → ℕ} {f : α → β} :
    ComputableInFPTTime ea eb κ f ↔
      ∃ (g : ℕ → ℕ) (c : ℕ), Computable g ∧
        Nonempty (TM2ComputableInParamTime ea eb
          (fun a ↦ g (κ a) * ((ea a).length + 1) ^ c) f) := by rfl

/-- Polynomial-factor characterization of `ComputableInFPTTime`: `f` is FPT-time computable if
and only if it is computable in time `g (κ a) * p.eval (ea a).length` for some computable
`g : ℕ → ℕ` and polynomial `p : Polynomial ℕ`. -/
theorem computableInFPTTime_iff_exists_poly {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {κ : α → ℕ} {f : α → β} :
    ComputableInFPTTime ea eb κ f ↔
      ∃ (g : ℕ → ℕ) (p : Polynomial ℕ), Computable g ∧
        Nonempty (TM2ComputableInParamTime ea eb (fun a ↦ g (κ a) * p.eval (ea a).length) f) := by
  constructor
  · rintro ⟨g, c, hg, ⟨M⟩⟩
    refine ⟨g, (Polynomial.X + 1) ^ c, hg, ⟨M.mono fun a ↦ ?_⟩⟩
    simp
  · rintro ⟨g, p, hg, ⟨M⟩⟩
    refine ⟨fun k ↦ g k * p.eval 1, p.natDegree, computable_mul hg (Computable.const _),
      ⟨M.mono fun a ↦ ?_⟩⟩
    calc g (κ a) * p.eval (ea a).length
        ≤ g (κ a) * (p.eval 1 * ((ea a).length + 1) ^ p.natDegree) :=
          Nat.mul_le_mul_left _ (poly_eval_le_eval_one_mul_pow p _)
      _ = g (κ a) * p.eval 1 * ((ea a).length + 1) ^ p.natDegree := (mul_assoc _ _ _).symm

/-- Every polynomial-time computable function is FPT-time computable with respect to any
parameterization `κ : α → ℕ`. -/
theorem ComputableInPolyTime.computableInFPTTime {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {κ : α → ℕ} {f : α → β}
    (hf : ComputableInPolyTime ea eb f) : ComputableInFPTTime ea eb κ f := by
  rcases computableInPolyTime_iff.mp hf with ⟨M⟩
  refine computableInFPTTime_iff_exists_poly.mpr
    ⟨fun _ ↦ 1, M.time, Computable.const 1, ⟨(TM2ComputableInParamTime.of_polyTime M).mono ?_⟩⟩
  intro a; simp

private lemma length_output_le_fpt {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {κ : α → ℕ} {f : α → β} {g : ℕ → ℕ} {c C : ℕ}
    (M : TM2ComputableInParamTime ea eb (fun a ↦ g (κ a) * ((ea a).length + 1) ^ c) f)
    (hc : c ≤ C) (h1 : 1 ≤ C) (a : α) :
    (eb (f a)).length ≤ (1 + g (κ a) * M.tm.stepPushBound) * ((ea a).length + 1) ^ C := by
  set N := (ea a).length + 1
  have hN1 : 1 ≤ N := Nat.succ_pos _
  have hpow1 : (ea a).length ≤ N ^ C :=
    (Nat.le_succ _).trans (by simpa only [pow_one] using Nat.pow_le_pow_right hN1 h1)
  have hpowc : N ^ c ≤ N ^ C := Nat.pow_le_pow_right hN1 hc
  calc (eb (f a)).length
      ≤ (ea a).length + g (κ a) * N ^ c * M.tm.stepPushBound := M.length_output_le a
    _ ≤ N ^ C + g (κ a) * M.tm.stepPushBound * N ^ C := by
        rw [show g (κ a) * N ^ c * M.tm.stepPushBound = g (κ a) * M.tm.stepPushBound * N ^ c by
          ring]
        exact Nat.add_le_add hpow1 (Nat.mul_le_mul_left _ hpowc)
    _ = (1 + g (κ a) * M.tm.stepPushBound) * N ^ C := by ring

/-- Every FPT-time computable function admits an FPT-type upper bound
`G (κ a) * ((ea a).length + 1) ^ C` on its output encoding length. -/
theorem ComputableInFPTTime.exists_output_length_bound {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {κ : α → ℕ} {f : α → β}
    (hf : ComputableInFPTTime ea eb κ f) :
    ∃ (G : ℕ → ℕ) (C : ℕ), Computable G ∧
      ∀ a, (eb (f a)).length ≤ G (κ a) * ((ea a).length + 1) ^ C := by
  rcases hf with ⟨g, c, hg, ⟨M⟩⟩
  exact ⟨fun k ↦ 1 + g k * M.tm.stepPushBound, max c 1,
    computable_add (Computable.const 1) (computable_mul hg (Computable.const _)),
    length_output_le_fpt M (le_max_left c 1) (le_max_right c 1)⟩

/-- Closure of `ComputableInFPTTime` under sequential composition when the intermediate parameter
is bounded by a computable function of the input parameter. -/
theorem ComputableInFPTTime.comp {α β γ αΓ βΓ γΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
    {κ₁ : α → ℕ} {κ₂ : β → ℕ} {f : α → β} {g : β → γ}
    (hf : ComputableInFPTTime ea eb κ₁ f) (hg : ComputableInFPTTime eb ec κ₂ g)
    (hκ : ∃ h : ℕ → ℕ, Computable h ∧ ∀ a, κ₂ (f a) ≤ h (κ₁ a)) :
    ComputableInFPTTime ea ec κ₁ (g ∘ f) := by
  rcases hf with ⟨g₁, c₁, hg₁, ⟨M₁⟩⟩; rcases hg with ⟨g₂, c₂, hg₂, ⟨M₂⟩⟩
  rcases hκ with ⟨h, hh, hκ_le⟩
  let d₁ := max c₁ 1; let C := max d₁ (d₁ * c₂)
  let B₁ : ℕ → ℕ := fun k ↦ 1 + g₁ k * M₁.tm.stepPushBound
  let G : ℕ → ℕ := fun k ↦ g₁ k + 2 * B₁ k + 2 + prefixMax g₂ (h k) * (B₁ k + 1) ^ c₂
  have hB₁ : Computable B₁ :=
    computable_add (Computable.const 1) (computable_mul hg₁ (Computable.const _))
  have hG : Computable G :=
    computable_add (computable_add
      (computable_add hg₁ (computable_mul (Computable.const 2) hB₁)) (Computable.const 2))
      (computable_mul ((computable_prefixMax hg₂).comp hh)
        (computable_pow_const (computable_add hB₁ (Computable.const 1)) c₂))
  refine ⟨G, C, hG, ⟨(M₁.comp M₂).mono fun a ↦ ?_⟩⟩
  set N := (ea a).length + 1
  have hN1 : 1 ≤ N := Nat.succ_pos _
  have hpow_c₁ : N ^ c₁ ≤ N ^ C :=
    Nat.pow_le_pow_right hN1 ((le_max_left c₁ 1).trans (le_max_left d₁ _))
  have hpow_d₁ : N ^ d₁ ≤ N ^ C := Nat.pow_le_pow_right hN1 (le_max_left d₁ _)
  have hpow_d₁c₂ : N ^ (d₁ * c₂) ≤ N ^ C := Nat.pow_le_pow_right hN1 (le_max_right d₁ _)
  have hlen : (eb (f a)).length ≤ B₁ (κ₁ a) * N ^ d₁ :=
    length_output_le_fpt M₁ (le_max_left c₁ 1) (le_max_right c₁ 1) a
  have hlen1 : (eb (f a)).length + 1 ≤ (B₁ (κ₁ a) + 1) * N ^ d₁ := by
    have h1 : 1 ≤ N ^ d₁ := Nat.one_le_pow d₁ N hN1
    nlinarith
  have hlen1_pow : ((eb (f a)).length + 1) ^ c₂ ≤ (B₁ (κ₁ a) + 1) ^ c₂ * N ^ C :=
    (Nat.pow_le_pow_left hlen1 c₂).trans <| by
      rw [mul_pow, ← pow_mul]; exact Nat.mul_le_mul_left _ hpow_d₁c₂
  have hterm1 : g₁ (κ₁ a) * N ^ c₁ ≤ g₁ (κ₁ a) * N ^ C := Nat.mul_le_mul_left _ hpow_c₁
  have hterm2 : 2 * (eb (f a)).length ≤ 2 * B₁ (κ₁ a) * N ^ C :=
    (Nat.mul_le_mul_left 2 hlen).trans <| by
      rw [← mul_assoc]; exact Nat.mul_le_mul_left _ hpow_d₁
  have hterm3 : 2 ≤ 2 * N ^ C := by
    simpa only [mul_one] using Nat.mul_le_mul_left 2 (Nat.one_le_pow C N hN1)
  have hterm4 : g₂ (κ₂ (f a)) * ((eb (f a)).length + 1) ^ c₂ ≤
      prefixMax g₂ (h (κ₁ a)) * (B₁ (κ₁ a) + 1) ^ c₂ * N ^ C :=
    (Nat.mul_le_mul (le_prefixMax g₂ (hκ_le a)) hlen1_pow).trans_eq (mul_assoc _ _ _).symm
  calc g₁ (κ₁ a) * N ^ c₁ + 2 * (eb (f a)).length + 2 +
          g₂ (κ₂ (f a)) * ((eb (f a)).length + 1) ^ c₂
      ≤ g₁ (κ₁ a) * N ^ C + 2 * B₁ (κ₁ a) * N ^ C + 2 * N ^ C +
          prefixMax g₂ (h (κ₁ a)) * (B₁ (κ₁ a) + 1) ^ c₂ * N ^ C := by omega
    _ = G (κ₁ a) * N ^ C := by dsimp [G]; ring

/-- Closure of `ComputableInFPTTime` under Cartesian pairing into `encodeProdList` over finite
target alphabets `βΓ` and `γΓ`. -/
theorem ComputableInFPTTime.prodMk {α β γ αΓ βΓ γΓ : Type} [Finite βΓ] [Finite γΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
    {κ : α → ℕ} {f₁ : α → β} {f₂ : α → γ}
    (hf₁ : ComputableInFPTTime ea eb κ f₁) (hf₂ : ComputableInFPTTime ea ec κ f₂) :
    ComputableInFPTTime ea (encodeProdList eb ec) κ (fun a ↦ (f₁ a, f₂ a)) := by
  let _ := Fintype.ofFinite βΓ; let _ := Fintype.ofFinite γΓ
  rcases hf₁ with ⟨g₁, c₁, hg₁, ⟨M₁⟩⟩; rcases hf₂ with ⟨g₂, c₂, hg₂, ⟨M₂⟩⟩
  let C := max (max c₁ c₂) 1
  let B₁ : ℕ → ℕ := fun k ↦ 1 + g₁ k * M₁.tm.stepPushBound
  let B₂ : ℕ → ℕ := fun k ↦ 1 + g₂ k * M₂.tm.stepPushBound
  let G : ℕ → ℕ := fun k ↦ 10 + g₁ k + g₂ k + 2 * B₁ k + 2 * B₂ k
  have hB₁ : Computable B₁ :=
    computable_add (Computable.const 1) (computable_mul hg₁ (Computable.const _))
  have hB₂ : Computable B₂ :=
    computable_add (Computable.const 1) (computable_mul hg₂ (Computable.const _))
  have hG : Computable G :=
    computable_add (computable_add
      (computable_add (computable_add (Computable.const 10) hg₁) hg₂)
      (computable_mul (Computable.const 2) hB₁)) (computable_mul (Computable.const 2) hB₂)
  refine ⟨G, C, hG, ⟨(M₁.prodMk M₂).mono fun a ↦ ?_⟩⟩
  set N := (ea a).length + 1
  have hN1 : 1 ≤ N := Nat.succ_pos _
  have hc₁ : c₁ ≤ C := (le_max_left c₁ c₂).trans (le_max_left _ 1)
  have hc₂ : c₂ ≤ C := (le_max_right c₁ c₂).trans (le_max_left _ 1)
  have hN_le : N ≤ N ^ C := by
    simpa only [pow_one] using Nat.pow_le_pow_right hN1 (le_max_right _ 1)
  have hlen₁ : (eb (f₁ a)).length ≤ B₁ (κ a) * N ^ C :=
    length_output_le_fpt M₁ hc₁ (le_max_right _ 1) a
  have hlen₂ : (ec (f₂ a)).length ≤ B₂ (κ a) * N ^ C :=
    length_output_le_fpt M₂ hc₂ (le_max_right _ 1) a
  have hlin : 3 * (ea a).length + 7 ≤ 10 * N ^ C :=
    (show 3 * (ea a).length + 7 ≤ 10 * N by omega).trans (Nat.mul_le_mul_left 10 hN_le)
  have hT₁ := Nat.mul_le_mul_left (g₁ (κ a)) (Nat.pow_le_pow_right hN1 hc₁)
  have hT₂ := Nat.mul_le_mul_left (g₂ (κ a)) (Nat.pow_le_pow_right hN1 hc₂)
  calc 3 * (ea a).length + 7 + g₁ (κ a) * N ^ c₁ + g₂ (κ a) * N ^ c₂ +
          2 * (eb (f₁ a)).length + 2 * (ec (f₂ a)).length
      ≤ 10 * N ^ C + g₁ (κ a) * N ^ C + g₂ (κ a) * N ^ C +
          2 * (B₁ (κ a) * N ^ C) + 2 * (B₂ (κ a) * N ^ C) := by omega
    _ = G (κ a) * N ^ C := by dsimp [G]; ring

/-- The parameterized complexity class $\mathrm{FPT}$ relative to encoding `ea` and
parameterization `κ : α → ℕ`: `L : Set α` is fixed-parameter tractable if its indicator function
is computable in FPT time. -/
def InFPT {α αΓ : Type} (ea : α → List αΓ) (κ : α → ℕ) (L : Set α) : Prop :=
  ∃ d : α → Bool, (∀ x, x ∈ L ↔ d x = true) ∧ ComputableInFPTTime ea encodeBool κ d

/-- Definitional unfolding of `Computability.InFPT`. -/
lemma inFPT_def {α αΓ : Type} (ea : α → List αΓ) (κ : α → ℕ) (L : Set α) :
    InFPT ea κ L =
      (∃ d : α → Bool, (∀ x, x ∈ L ↔ d x = true) ∧ ComputableInFPTTime ea encodeBool κ d) := by rfl

/-- Equivalence characterization of `Computability.InFPT`. -/
@[simp, grind =] lemma inFPT_iff {α αΓ : Type} {ea : α → List αΓ} {κ : α → ℕ} {L : Set α} :
    InFPT ea κ L ↔
      ∃ d : α → Bool, (∀ x, x ∈ L ↔ d x = true) ∧ ComputableInFPTTime ea encodeBool κ d := by rfl

/-- Inclusion $\mathrm{P} \subseteq \mathrm{FPT}$ for every parameterization `κ : α → ℕ`. -/
theorem InP.inFPT {α αΓ : Type} {ea : α → List αΓ} {κ : α → ℕ} {L : Set α} (hL : InP ea L) :
    InFPT ea κ L :=
  let ⟨d, hdL, hdP⟩ := inP_iff.mp hL; ⟨d, hdL, hdP.computableInFPTTime⟩

/-- The empty language belongs to `InFPT ea κ` over any finite alphabet `αΓ`. -/
theorem InFPT.empty {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) (κ : α → ℕ) :
    InFPT ea κ (∅ : Set α) := (InP.empty ea).inFPT

/-- The universal language belongs to `InFPT ea κ` over any finite alphabet `αΓ`. -/
theorem InFPT.univ {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) (κ : α → ℕ) :
    InFPT ea κ (Set.univ : Set α) := (InP.univ ea).inFPT

/-- Closure of `InFPT` under set complement. -/
theorem InFPT.compl {α αΓ : Type} {ea : α → List αΓ} {κ : α → ℕ} {L : Set α} (hL : InFPT ea κ L) :
    InFPT ea κ Lᶜ := by
  rcases hL with ⟨d, hdL, hdFPT⟩
  have hnot : ComputableInFPTTime encodeBool encodeBool (fun _ : Bool ↦ 0) Bool.not :=
    (computableInPolyTime_iff.mpr ⟨notComputableInPolyTime⟩).computableInFPTTime
  exact ⟨Bool.not ∘ d, fun x ↦ by simp [Set.mem_compl_iff, hdL x],
    hdFPT.comp hnot ⟨fun _ ↦ 0, Computable.const 0, fun _ ↦ le_rfl⟩⟩

/-- Closure of `InFPT` under binary union. -/
theorem InFPT.union {α αΓ : Type} {ea : α → List αΓ} {κ : α → ℕ} {L₁ L₂ : Set α}
    (h₁ : InFPT ea κ L₁) (h₂ : InFPT ea κ L₂) : InFPT ea κ (L₁ ∪ L₂) := by
  rcases h₁ with ⟨d₁, hd₁, hf₁⟩; rcases h₂ with ⟨d₂, hd₂, hf₂⟩
  have hor : ComputableInFPTTime (encodeProdList encodeBool encodeBool) encodeBool
      (fun _ : Bool × Bool ↦ 0) (fun p ↦ p.1 || p.2) :=
    (computableInPolyTime_iff.mpr ⟨orComputableInPolyTime⟩).computableInFPTTime
  exact ⟨fun x ↦ d₁ x || d₂ x, fun x ↦ by simp [Set.mem_union, hd₁ x, hd₂ x],
    (hf₁.prodMk hf₂).comp hor ⟨fun _ ↦ 0, Computable.const 0, fun _ ↦ le_rfl⟩⟩

/-- Closure of `InFPT` under binary intersection. -/
theorem InFPT.inter {α αΓ : Type} {ea : α → List αΓ} {κ : α → ℕ} {L₁ L₂ : Set α}
    (h₁ : InFPT ea κ L₁) (h₂ : InFPT ea κ L₂) : InFPT ea κ (L₁ ∩ L₂) := by
  rcases h₁ with ⟨d₁, hd₁, hf₁⟩; rcases h₂ with ⟨d₂, hd₂, hf₂⟩
  have hand : ComputableInFPTTime (encodeProdList encodeBool encodeBool) encodeBool
      (fun _ : Bool × Bool ↦ 0) (fun p ↦ p.1 && p.2) :=
    (computableInPolyTime_iff.mpr ⟨andComputableInPolyTime⟩).computableInFPTTime
  exact ⟨fun x ↦ d₁ x && d₂ x, fun x ↦ by simp [Set.mem_inter_iff, hd₁ x, hd₂ x],
    (hf₁.prodMk hf₂).comp hand ⟨fun _ ↦ 0, Computable.const 0, fun _ ↦ le_rfl⟩⟩

/-- Parameterized many-one FPT-reducibility (`L₁ ≤_FPT L₂`): there exist an FPT-time computable
reduction `r : α → β` and a computable parameter bound `g : ℕ → ℕ` such that `κ₂ (r x) ≤ g (κ₁ x)`
and `x ∈ L₁ ↔ r x ∈ L₂` for all `x : α`. -/
def FPTReducible {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (κ₁ : α → ℕ) (κ₂ : β → ℕ) (L₁ : Set α) (L₂ : Set β) : Prop :=
  ∃ (r : α → β) (g : ℕ → ℕ),
    ComputableInFPTTime ea eb κ₁ r ∧ Computable g ∧
      (∀ x, κ₂ (r x) ≤ g (κ₁ x)) ∧ (∀ x, x ∈ L₁ ↔ r x ∈ L₂)

/-- Definitional unfolding of `Computability.FPTReducible`. -/
lemma fptReducible_def {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (κ₁ : α → ℕ) (κ₂ : β → ℕ) (L₁ : Set α) (L₂ : Set β) :
    FPTReducible ea eb κ₁ κ₂ L₁ L₂ =
      (∃ (r : α → β) (g : ℕ → ℕ),
        ComputableInFPTTime ea eb κ₁ r ∧ Computable g ∧
          (∀ x, κ₂ (r x) ≤ g (κ₁ x)) ∧ (∀ x, x ∈ L₁ ↔ r x ∈ L₂)) := by rfl

/-- Equivalence characterization of `Computability.FPTReducible`. -/
@[simp, grind =] lemma fptReducible_iff {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {κ₁ : α → ℕ} {κ₂ : β → ℕ} {L₁ : Set α} {L₂ : Set β} :
    FPTReducible ea eb κ₁ κ₂ L₁ L₂ ↔
      ∃ (r : α → β) (g : ℕ → ℕ),
        ComputableInFPTTime ea eb κ₁ r ∧ Computable g ∧
          (∀ x, κ₂ (r x) ≤ g (κ₁ x)) ∧ (∀ x, x ∈ L₁ ↔ r x ∈ L₂) := by rfl

/-- Reflexivity of parameterized FPT-reducibility over any finite alphabet `αΓ`. -/
theorem FPTReducible.refl {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) (κ : α → ℕ) (L : Set α) :
    FPTReducible ea ea κ κ L L :=
  ⟨id, id, (computableInPolyTime_id ea).computableInFPTTime, Computable.id,
    fun _ ↦ le_rfl, fun _ ↦ Iff.rfl⟩

/-- Transitivity of parameterized FPT-reducibility. -/
theorem FPTReducible.trans {α β γ αΓ βΓ γΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
    {κ₁ : α → ℕ} {κ₂ : β → ℕ} {κ₃ : γ → ℕ} {L₁ : Set α} {L₂ : Set β} {L₃ : Set γ}
    (h₁₂ : FPTReducible ea eb κ₁ κ₂ L₁ L₂) (h₂₃ : FPTReducible eb ec κ₂ κ₃ L₂ L₃) :
    FPTReducible ea ec κ₁ κ₃ L₁ L₃ := by
  rcases h₁₂ with ⟨r₁, g₁, hr₁, hg₁, hκ₁, hL₁⟩; rcases h₂₃ with ⟨r₂, g₂, hr₂, hg₂, hκ₂, hL₂⟩
  exact ⟨r₂ ∘ r₁, fun k ↦ prefixMax g₂ (g₁ k), hr₁.comp hr₂ ⟨g₁, hg₁, hκ₁⟩,
    (computable_prefixMax hg₂).comp hg₁, fun x ↦ (hκ₂ (r₁ x)).trans (le_prefixMax g₂ (hκ₁ x)),
    fun x ↦ (hL₁ x).trans (hL₂ (r₁ x))⟩

/-- Every polynomial-time many-one reduction whose output parameter is bounded by a computable
function of the input parameter is an FPT-reduction. -/
theorem FPTReducible.of_polyTime {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {κ₁ : α → ℕ} {κ₂ : β → ℕ}
    {L₁ : Set α} {L₂ : Set β} {f : α → β} {g : ℕ → ℕ}
    (hf : ComputableInPolyTime ea eb f) (hg : Computable g)
    (hκ : ∀ x, κ₂ (f x) ≤ g (κ₁ x)) (hL : ∀ x, x ∈ L₁ ↔ f x ∈ L₂) :
    FPTReducible ea eb κ₁ κ₂ L₁ L₂ := ⟨f, g, hf.computableInFPTTime, hg, hκ, hL⟩

/-- Downward closure of `InFPT` under parameterized FPT-reductions. -/
theorem InFPT.of_fptReducible {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {κ₁ : α → ℕ} {κ₂ : β → ℕ} {L₁ : Set α} {L₂ : Set β}
    (hred : FPTReducible ea eb κ₁ κ₂ L₁ L₂) (h₂ : InFPT eb κ₂ L₂) : InFPT ea κ₁ L₁ := by
  rcases hred with ⟨r, g, hr, hg, hκ, hL⟩; rcases h₂ with ⟨d, hdL, hdFPT⟩
  exact ⟨d ∘ r, fun x ↦ (hL x).trans (hdL (r x)), hr.comp hdFPT ⟨g, hg, hκ⟩⟩

/-- A parameterized decision problem over instance type `α` with natural-number parameter. -/
abbrev ParamLanguage (α : Type) := Set (α × ℕ)

/-- Membership of `L : ParamLanguage α` in $\mathrm{FPT}$ under `encodeParam ea` and `Prod.snd`. -/
def InFPTParam {α αΓ : Type} (ea : α → List αΓ) (L : ParamLanguage α) : Prop :=
  InFPT (encodeParam ea) Prod.snd L

/-- Definitional unfolding of `Computability.InFPTParam`. -/
lemma inFPTParam_def {α αΓ : Type} (ea : α → List αΓ) (L : ParamLanguage α) :
    InFPTParam ea L = InFPT (encodeParam ea) Prod.snd L := by rfl

/-- Equivalence characterization of `Computability.InFPTParam`. -/
@[simp, grind =] lemma inFPTParam_iff {α αΓ : Type} {ea : α → List αΓ} {L : ParamLanguage α} :
    InFPTParam ea L ↔ InFPT (encodeParam ea) Prod.snd L := by rfl

/-- Parameterized FPT-reducibility between `ParamLanguage` problems under `encodeParam` and
`Prod.snd`. -/
def FPTReducibleParam {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (L₁ : ParamLanguage α) (L₂ : ParamLanguage β) : Prop :=
  FPTReducible (encodeParam ea) (encodeParam eb) Prod.snd Prod.snd L₁ L₂

/-- Definitional unfolding of `Computability.FPTReducibleParam`. -/
lemma fptReducibleParam_def {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (L₁ : ParamLanguage α) (L₂ : ParamLanguage β) :
    FPTReducibleParam ea eb L₁ L₂ =
      FPTReducible (encodeParam ea) (encodeParam eb) Prod.snd Prod.snd L₁ L₂ := by rfl

/-- Equivalence characterization of `Computability.FPTReducibleParam`. -/
@[simp, grind =] lemma fptReducibleParam_iff {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {L₁ : ParamLanguage α} {L₂ : ParamLanguage β} :
    FPTReducibleParam ea eb L₁ L₂ ↔
      FPTReducible (encodeParam ea) (encodeParam eb) Prod.snd Prod.snd L₁ L₂ := by rfl

/-- Downward closure of `InFPTParam` under `FPTReducibleParam`. -/
theorem InFPTParam.of_fptReducibleParam {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {L₁ : ParamLanguage α} {L₂ : ParamLanguage β}
    (hred : FPTReducibleParam ea eb L₁ L₂) (h₂ : InFPTParam eb L₂) : InFPTParam ea L₁ :=
  InFPT.of_fptReducible hred h₂

/-- Non-vacuity witness: `∅` over `Bool × ℕ` belongs to `InFPTParam encodeBool`. -/
theorem inFPT_empty_paramBool_witness : InFPTParam encodeBool (∅ : ParamLanguage Bool) :=
  InFPT.empty (encodeParam encodeBool) Prod.snd

/-- Non-vacuity witness: `Set.univ` over `Bool × ℕ` belongs to `InFPTParam encodeBool`. -/
theorem inFPT_univ_paramBool_witness : InFPTParam encodeBool (Set.univ : ParamLanguage Bool) :=
  InFPT.univ (encodeParam encodeBool) Prod.snd

/-- Non-vacuity witness: `L = {(b, k) : Bool × ℕ | b = true}` belongs to
`InFPT (encodeParam encodeBool) Prod.snd`, admits yes-instance `(true, 0)` and no-instance
`(false, 0)`, and satisfies `FPTReducible ... L L`. -/
theorem inFPT_paramBoolFst_witness :
    let L : ParamLanguage Bool := {p : Bool × ℕ | p.1 = true}
    InFPT (encodeParam encodeBool) Prod.snd L ∧ (true, 0) ∈ L ∧ (false, 0) ∉ L ∧
      FPTReducible (encodeParam encodeBool) (encodeParam encodeBool) Prod.snd Prod.snd L L := by
  refine ⟨?_, rfl, by decide, FPTReducible.refl (encodeParam encodeBool) Prod.snd _⟩
  refine ⟨Prod.fst, fun _ ↦ Iff.rfl, ?_⟩
  rw [encodeParam_def]
  exact (computableInPolyTime_fst encodeBool encodeBinaryNat).computableInFPTTime

end Computability
