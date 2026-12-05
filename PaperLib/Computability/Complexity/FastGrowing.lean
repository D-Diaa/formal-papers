module

public import PaperLib.Computability.Complexity.FastGrowingHierarchy
public import PaperLib.Computability.Complexity.KarpReduction.Basic

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.FinCases

import all PaperLib.Computability.Complexity.KarpReduction.Basic
import all PaperLib.Computability.Complexity.PolynomialTime.Basic
import all PaperLib.Computability.Complexity.PolynomialTime.Defs

/-!
# Extended Grzegorczyk Hierarchy and Fast-Growing Complexity Classes

This module develops sequential composition of time-bounded multi-stack Turing machines
(`Turing.TM2ComputableInTime.comp`), the extended Grzegorczyk hierarchy $\mathscr{F}_\alpha$
(`Computability.InExtGrzegorczyk`), single-application fast-growing bounds $\mathbf{F}^\star_\alpha$
and normed-WQO length domination (`Order.IsFGBoundedNWQO`), and Schmitz's ordinal-indexed
deterministic fast-growing complexity classes $\mathbf{F}_\alpha$
(`Computability.InFastGrowingClass`), including $\mathbf{TOWER} = \mathbf{F}_3$,
$\mathbf{ACK} = \mathbf{F}_\omega$, and $\mathbf{HACK} = \mathbf{F}_{\omega^\omega}$.

## Main declarations

* `Turing.TM2ComputableInTime.comp`: sequential splicing of time-bounded multi-stack Turing
  machines with monotone second-stage step bound.
* `Computability.EventuallyBoundedBy`, `Computability.InExtGrzegorczyk`,
  `Computability.InExtGrzegorczykLt`, `Computability.InFastGrowingOneApp`,
  `Order.IsFGBoundedNWQO`: eventual domination, extended Grzegorczyk levels $\mathscr{F}_\alpha$ and
  $\mathscr{F}_{<\alpha}$, single-application class $\mathbf{F}^\star_\alpha$, and normed-WQO length
  bounds $\mathbf{Q} \sqsubseteq \mathbf{F}^\star_\alpha$.
* `Computability.InFastGrowingClass`, `Computability.FastGrowingManyOneReducible`,
  `Computability.IsFastGrowingHard`, `Computability.IsFastGrowingComplete`,
  `Computability.InTowerClass`, `Computability.InAckermannClass`,
  `Computability.IsAckermannHard`, `Computability.IsAckermannComplete`,
  `Computability.InHyperAckermannClass`, `Computability.IsHyperAckermannHard`,
  `Computability.IsHyperAckermannComplete`: fast-growing complexity classes, $\mathscr{F}_{<\alpha}$
  and polynomial-time many-one reductions, Boolean closure, and cross-encoding hardness transfer.
-/

public section

namespace Turing

open Computability StateTransition

private abbrev TCompK (K₁ K₂ : Type) := (K₁ ⊕ K₂) ⊕ Unit

private abbrev TCompΛ (Λ₁ Λ₂ : Type) := (Λ₁ ⊕ Λ₂) ⊕ Bool

private abbrev tcompΓ {K₁ K₂ : Type} (Γ₁ : K₁ → Type) (Γ₂ : K₂ → Type) (βΓ : Type) :
    TCompK K₁ K₂ → Type
  | .inl (.inl k) => Γ₁ k | .inl (.inr k) => Γ₂ k | .inr () => βΓ

/-- Sequential composition of time-bounded multi-stack Turing machines when the second machine's
time bound `h₂.time` is monotone. -/
noncomputable def TM2ComputableInTime.comp {α β γ αΓ βΓ γΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ} {f : α → β} {g : β → γ}
    (h₁ : TM2ComputableInTime ea eb f) (h₂ : TM2ComputableInTime eb ec g)
    (hmono : Monotone h₂.time) :
    TM2ComputableInTime ea ec (g ∘ f) := by
  let _ := h₁.tm.kDecidableEq; let _ := h₂.tm.kDecidableEq
  let _ := h₁.tm.kFin; let _ := h₂.tm.kFin
  let _ := h₁.tm.ΛFin; let _ := h₂.tm.ΛFin
  let _ := h₁.tm.σFin; let _ := h₂.tm.σFin
  let _ := h₁.tm.Γk₀Fin; let _ := h₂.tm.Γk₀Fin
  let _ : Fintype βΓ := Fintype.ofEquiv _ h₂.inputAlphabet
  let K' := TCompK h₁.tm.K h₂.tm.K
  let Γ' := tcompΓ h₁.tm.Γ h₂.tm.Γ βΓ
  let Λ' := TCompΛ h₁.tm.Λ h₂.tm.Λ
  let σ' := h₁.tm.σ × h₂.tm.σ × Option βΓ × Option (h₂.tm.Γ h₂.tm.k₀)
  let v₀ : σ' := (h₁.tm.initialState, h₂.tm.initialState, none, none)
  let injK₁ : h₁.tm.K → K' := Sum.inl ∘ Sum.inl
  let injK₂ : h₂.tm.K → K' := Sum.inl ∘ Sum.inr
  let injΛ₁ : h₁.tm.Λ → Λ' := Sum.inl ∘ Sum.inl
  let injΛ₂ : h₂.tm.Λ → Λ' := Sum.inl ∘ Sum.inr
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
  let B₁ (n : ℕ) : ℕ := n + h₁.time n * h₁.tm.stepPushBound
  let tBound (n : ℕ) : ℕ := h₁.time n + 2 * B₁ n + 2 + h₂.time (B₁ n)
  let instΓk₀ : Fintype (Γ' (injK₁ h₁.tm.k₀)) := h₁.tm.Γk₀Fin
  refine
    { tm := { K := K', k₀ := injK₁ h₁.tm.k₀, k₁ := injK₂ h₂.tm.k₁, Γ := Γ',
              Λ := Λ', main := injΛ₁ h₁.tm.main, σ := σ', initialState := v₀,
              Γk₀Fin := instΓk₀, m := prog }
      inputAlphabet := h₁.inputAlphabet, outputAlphabet := h₂.outputAlphabet, time := tBound
      outputsFun := fun a ↦ ?_ }
  let in₁ := (ea a).map h₁.inputAlphabet.invFun
  let mid := eb (f a)
  let out₁ := mid.map h₁.outputAlphabet.invFun
  let in₂ := mid.map h₂.inputAlphabet.invFun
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
  have hp₁ : ∃ s ≤ h₁.time (ea a).length,
      (flip bind (TM2.step prog))^[s]
        (some (liftCfg injK₁ injΛ₁ (some (.inr false))
          (fun v ↦ (v, h₂.tm.initialState, none, none)) mkStk₁ init₁)) =
        some (liftCfg injK₁ injΛ₁ (some (.inr false))
          (fun v ↦ (v, h₂.tm.initialState, none, none)) mkStk₁ halt₁) :=
    ⟨hout₁.steps, hout₁.steps_le_m, iterate_liftStmt injK₁ injΛ₁ (some (.inr false))
      (fun s ↦ s.1) (fun s v ↦ (v, s.2)) (fun v ↦ (v, h₂.tm.initialState, none, none))
      (fun _ ↦ rfl) (fun _ _ ↦ rfl) mkStk₁ (fun _ _ ↦ rfl)
      (fun S k u ↦ by
        funext j; rcases j with ((k' | _) | ⟨⟩)
        · by_cases hk : k' = k
          · subst hk; simp [mkStk₁, injK₁]
          · rw [Function.update_of_ne (a := Sum.inl (Sum.inl k')) (a' := injK₁ k)
              (fun h ↦ hk (Sum.inl.inj (Sum.inl.inj h)))]
            simp [mkStk₁, hk]
        · rfl
        · rfl)
      (h₁.tm.m : h₁.tm.Λ → TM2.Stmt (fun k ↦ Γ' (injK₁ k)) h₁.tm.Λ h₁.tm.σ) prog (fun _ ↦ rfl)
      hout₁.steps (by exact hout₁.evals_in_steps)⟩
  have hcfg₁_end : liftCfg injK₁ injΛ₁ (some (.inr false))
      (fun v ↦ (v, h₂.tm.initialState, none, none)) mkStk₁ halt₁ =
      ⟨some (.inr false), v₀,
        Function.update (Function.update emptyStk (injK₁ h₁.tm.k₁) out₁) (.inr ()) []⟩ :=
    cfg_ext rfl rfl fun
      | .inl (.inl k) => by
        dsimp only [liftCfg, mkStk₁, halt₁, haltList, emptyStk]
        rw [Function.update_of_ne (fun h : Sum.inl (Sum.inl k) = Sum.inr () ↦ nomatch h)]
        by_cases hk : k = h₁.tm.k₁
        · subst hk; simp [injK₁]
        · rw [Function.update_of_ne (fun h : Sum.inl (Sum.inl k) = injK₁ h₁.tm.k₁ ↦
            hk (Sum.inl.inj (Sum.inl.inj h)))]; simp [hk]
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
      Function.update (Function.update emptyStk (.inr ()) mid.reverse) (injK₂ h₂.tm.k₀) [] := by
    funext j; rcases j with ((k | k) | u)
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
    · cases u
      rw [Function.update_self,
        Function.update_of_ne (a := (Sum.inr () : K')) (a' := injK₂ h₂.tm.k₀)
          (fun h ↦ nomatch h),
        Function.update_self]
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
        by_cases hk : k = h₂.tm.k₀
        · subst hk; simp [injK₂]
        · rw [Function.update_of_ne (fun h : Sum.inl (Sum.inr k) = injK₂ h₂.tm.k₀ ↦
            hk (Sum.inr.inj (Sum.inl.inj h))),
            Function.update_of_ne (fun h : Sum.inl (Sum.inr k) = Sum.inr () ↦ nomatch h)]
          simp [hk]
  rw [hcfg₂_start] at hp_rev₂
  have hout₂ := h₂.outputsFun (f a)
  have hp₂ : ∃ s ≤ h₂.time mid.length,
      (flip bind (TM2.step prog))^[s]
        (some (liftCfg injK₂ injΛ₂ none
          (fun v ↦ (h₁.tm.initialState, v, none, none)) mkStk₂ init₂)) =
        some (liftCfg injK₂ injΛ₂ none
          (fun v ↦ (h₁.tm.initialState, v, none, none)) mkStk₂ halt₂) :=
    ⟨hout₂.steps, hout₂.steps_le_m, iterate_liftStmt injK₂ injΛ₂ none
      (fun s ↦ s.2.1) (fun s v ↦ (s.1, v, s.2.2)) (fun v ↦ (h₁.tm.initialState, v, none, none))
      (fun _ ↦ rfl) (fun _ _ ↦ rfl) mkStk₂ (fun _ _ ↦ rfl)
      (fun S k u ↦ by
        funext j; rcases j with ((_ | k') | ⟨⟩)
        · rfl
        · by_cases hk : k' = k
          · subst hk; simp [mkStk₂, injK₂]
          · rw [Function.update_of_ne (a := Sum.inl (Sum.inr k')) (a' := injK₂ k)
              (fun h ↦ hk (Sum.inr.inj (Sum.inl.inj h)))]
            simp [mkStk₂, hk]
        · rfl)
      (h₂.tm.m : h₂.tm.Λ → TM2.Stmt (fun k ↦ Γ' (injK₂ k)) h₂.tm.Λ h₂.tm.σ) prog (fun _ ↦ rfl)
      hout₂.steps (by exact hout₂.evals_in_steps)⟩
  have hev_final : ∃ s ≤ tBound (ea a).length,
      (flip bind (TM2.step prog))^[s]
        (some (liftCfg injK₁ injΛ₁ (some (.inr false))
          (fun v ↦ (v, h₂.tm.initialState, none, none)) mkStk₁ init₁)) =
        some (liftCfg injK₂ injΛ₂ none
          (fun v ↦ (h₁.tm.initialState, v, none, none)) mkStk₂ halt₂) := by
    rcases exists_iterate_trans (exists_iterate_trans (exists_iterate_trans hp₁ hp_rev₁) hp_rev₂)
      hp₂ with ⟨s, hs, hev⟩
    have hmid_le : mid.length ≤ B₁ (ea a).length := by
      have hlen := hout₁.length_le
      simpa only [in₁, out₁, List.length_map, B₁] using hlen
    have ht2_le : h₂.time mid.length ≤ h₂.time (B₁ (ea a).length) := hmono hmid_le
    have hout₁_len : out₁.length = mid.length := by simp [out₁]
    have hmrev_len : mid.reverse.length = mid.length := List.length_reverse
    refine ⟨s, hs.trans ?_, hev⟩
    dsimp only [tBound]; omega
  refine @outputsInTimeOfExists K' _ _ (injK₁ h₁.tm.k₀) (injK₂ h₂.tm.k₁) Γ' instΓk₀ Λ' _
    (injΛ₁ h₁.tm.main) σ' _ v₀ prog (in₁ : List (Γ' (injK₁ h₁.tm.k₀)))
    (out₂ : List (Γ' (injK₂ h₂.tm.k₁))) (tBound (ea a).length)
    (liftCfg injK₁ injΛ₁ (some (.inr false))
      (fun v ↦ (v, h₂.tm.initialState, none, none)) mkStk₁ init₁)
    (liftCfg injK₂ injΛ₂ none
      (fun v ↦ (h₁.tm.initialState, v, none, none)) mkStk₂ halt₂)
    ⟨rfl, rfl, by simp [liftCfg, mkStk₁, init₁, initList, injK₁], fun j hj ↦ ?_⟩
    ⟨rfl, rfl, by simp [liftCfg, mkStk₂, halt₂, haltList, injK₂], fun j hj ↦ ?_⟩ hev_final
  · rcases j with ((k | _) | ⟨⟩)
    · simp [liftCfg, mkStk₁, init₁, initList, show k ≠ h₁.tm.k₀ from fun h ↦ hj (h ▸ rfl)]
    · rfl
    · rfl
  · rcases j with ((_ | k) | ⟨⟩)
    · rfl
    · simp [liftCfg, mkStk₂, halt₂, haltList, show k ≠ h₂.tm.k₁ from fun h ↦ hj (h ▸ rfl)]
    · rfl

end Turing

namespace Computability

open Ordinal Order Turing

/-- Eventual domination of a multivariate arithmetic function `f : (Fin k → ℕ) → ℕ` by a unary
function `g : ℕ → ℕ`. -/
def EventuallyBoundedBy {k : ℕ} (f : (Fin k → ℕ) → ℕ) (g : ℕ → ℕ) : Prop :=
  ∃ M : ℕ, ∀ v : Fin k → ℕ, M ≤ Finset.univ.sup v → f v ≤ g (Finset.univ.sup v)

@[simp]
theorem eventuallyBoundedBy_iff {k : ℕ} {f : (Fin k → ℕ) → ℕ} {g : ℕ → ℕ} :
    EventuallyBoundedBy f g ↔
      ∃ M : ℕ, ∀ v : Fin k → ℕ, M ≤ Finset.univ.sup v → f v ≤ g (Finset.univ.sup v) := Iff.rfl

/-- Extended Grzegorczyk hierarchy level $\mathscr{F}_\alpha$, generated from zero, binary addition,
projections, and $\{F_\beta \mid \beta \le \alpha\}$ under substitution and limited primitive
recursion. -/
inductive InExtGrzegorczyk (α : Ordinal.{0}) : ∀ {k : ℕ}, ((Fin k → ℕ) → ℕ) → Prop
  | zero {k : ℕ} : InExtGrzegorczyk α (fun _ : Fin k → ℕ ↦ 0)
  | add : InExtGrzegorczyk α (fun v : Fin 2 → ℕ ↦ v 0 + v 1)
  | proj {k : ℕ} (i : Fin k) : InExtGrzegorczyk α (fun v : Fin k → ℕ ↦ v i)
  | fgh {β : Ordinal.{0}} (hβ : β ≤ α) :
      InExtGrzegorczyk α (fun v : Fin 1 → ℕ ↦ fastGrowingHierarchy β (v 0))
  | comp {p k : ℕ} {h₀ : (Fin p → ℕ) → ℕ} {hs : Fin p → (Fin k → ℕ) → ℕ} :
      InExtGrzegorczyk α h₀ → (∀ i : Fin p, InExtGrzegorczyk α (hs i)) →
      InExtGrzegorczyk α (fun v ↦ h₀ (fun i ↦ hs i v))
  | limRec {n : ℕ} {h₀ : (Fin n → ℕ) → ℕ} {h₁ : (Fin (n + 2) → ℕ) → ℕ}
      {g : (Fin 1 → ℕ) → ℕ} {f : (Fin (n + 1) → ℕ) → ℕ} :
      InExtGrzegorczyk α h₀ → InExtGrzegorczyk α h₁ → InExtGrzegorczyk α g →
      (∀ xs : Fin n → ℕ, f (Fin.cons 0 xs) = h₀ xs) →
      (∀ (y : ℕ) (xs : Fin n → ℕ),
        f (Fin.cons (y + 1) xs) = h₁ (Fin.cons y (Fin.snoc xs (f (Fin.cons y xs))))) →
      (∀ v : Fin (n + 1) → ℕ, f v ≤ g (fun _ ↦ Finset.univ.sup v)) →
      InExtGrzegorczyk α f

/-- Strict union $\mathscr{F}_{<\alpha} = \bigcup_{\beta < \alpha} \mathscr{F}_\beta$. -/
def InExtGrzegorczykLt (α : Ordinal.{0}) {k : ℕ} (f : (Fin k → ℕ) → ℕ) : Prop :=
  ∃ β < α, InExtGrzegorczyk β f

@[simp]
theorem inExtGrzegorczykLt_iff {α : Ordinal.{0}} {k : ℕ} {f : (Fin k → ℕ) → ℕ} :
    InExtGrzegorczykLt α f ↔ ∃ β < α, InExtGrzegorczyk β f := Iff.rfl

/-- Single-application fast-growing function class
$\mathbf{F}^\star_\alpha = \{F_\alpha \circ h \mid h \in \mathscr{F}_{<\alpha}\}$. -/
def InFastGrowingOneApp (α : Ordinal.{0}) (g : ℕ → ℕ) : Prop :=
  ∃ h : (Fin 1 → ℕ) → ℕ, InExtGrzegorczykLt α h ∧
    ∀ x : ℕ, g x = fastGrowingHierarchy α (h (fun _ ↦ x))

@[simp]
theorem inFastGrowingOneApp_iff {α : Ordinal.{0}} {g : ℕ → ℕ} :
    InFastGrowingOneApp α g ↔
      ∃ h : (Fin 1 → ℕ) → ℕ, InExtGrzegorczykLt α h ∧
        ∀ x : ℕ, g x = fastGrowingHierarchy α (h (fun _ ↦ x)) := Iff.rfl

/-- Monotonicity $\mathscr{F}_{\alpha_1} \subseteq \mathscr{F}_{\alpha_2}$ for
$\alpha_1 \le \alpha_2$. -/
theorem InExtGrzegorczyk.mono {α₁ α₂ : Ordinal.{0}} (h : α₁ ≤ α₂) {k : ℕ}
    {f : (Fin k → ℕ) → ℕ} (hf : InExtGrzegorczyk α₁ f) : InExtGrzegorczyk α₂ f := by
  induction hf with
  | zero => exact .zero
  | add => exact .add
  | proj i => exact .proj i
  | fgh hβ => exact .fgh (hβ.trans h)
  | comp _ _ ih₀ ihs => exact .comp ih₀ ihs
  | limRec _ _ _ h0 hstep hbd ih₀ ih₁ ihg => exact .limRec ih₀ ih₁ ihg h0 hstep hbd

private lemma inExtGrzegorczyk_add_fn {α : Ordinal.{0}} {k : ℕ}
    {f₁ f₂ : (Fin k → ℕ) → ℕ} (h₁ : InExtGrzegorczyk α f₁) (h₂ : InExtGrzegorczyk α f₂) :
    InExtGrzegorczyk α (fun v ↦ f₁ v + f₂ v) := by
  let hs : Fin 2 → (Fin k → ℕ) → ℕ := fun i ↦ if i.1 = 0 then f₁ else f₂
  have hcomp := InExtGrzegorczyk.comp (α := α) (hs := hs) InExtGrzegorczyk.add fun i ↦ by
    fin_cases i <;> simp [hs, h₁, h₂]
  simpa [hs] using hcomp

private lemma inExtGrzegorczyk_const {α : Ordinal.{0}} (hα : α < Ordinal.epsilon 0) {k : ℕ}
    (c : ℕ) : InExtGrzegorczyk α (fun _ : Fin k → ℕ ↦ c) := by
  induction c with
  | zero => exact .zero
  | succ c ih =>
    have hone : InExtGrzegorczyk α (fun _ : Fin k → ℕ ↦ 1) := by
      have h := InExtGrzegorczyk.comp (InExtGrzegorczyk.fgh (le_refl α))
        (fun _ : Fin 1 ↦ (InExtGrzegorczyk.zero (k := k)))
      simpa [fastGrowingHierarchy_apply_zero hα] using h
    exact inExtGrzegorczyk_add_fn ih hone

private lemma mul_le_fastGrowingHierarchy_two (y x : ℕ) :
    y * x ≤ fastGrowingHierarchy 2 (max y x) := by
  rw [fastGrowingHierarchy_two]
  let z := max y x
  have hyz : y ≤ z := le_max_left y x
  have hxz : x ≤ z := le_max_right y x
  have hmul : y * x ≤ z * z := Nat.mul_le_mul hyz hxz
  have hz1 : z + 1 ≤ 2 ^ (z + 1) := (Nat.lt_two_pow_self (n := z + 1)).le
  have hsq : z * z + 1 ≤ 2 ^ (z + 1) * (z + 1) := by
    calc
      z * z + 1 ≤ (z + 1) * (z + 1) := by
        have : (z + 1) * (z + 1) = z * z + 2 * z + 1 := by ring
        omega
      _ ≤ 2 ^ (z + 1) * (z + 1) := Nat.mul_le_mul_right (z + 1) hz1
  change y * x ≤ 2 ^ (z + 1) * (z + 1) - 1
  omega

private lemma inExtGrzegorczyk_two_mul_bin :
    InExtGrzegorczyk 2 (fun v : Fin 2 → ℕ ↦ v 0 * v 1) := by
  have h0 : InExtGrzegorczyk 2 (fun _ : Fin 1 → ℕ ↦ 0) := .zero
  have h1 : InExtGrzegorczyk 2 (fun u : Fin 3 → ℕ ↦ u 1 + u 2) :=
    inExtGrzegorczyk_add_fn (.proj 1) (.proj 2)
  have hg : InExtGrzegorczyk 2 (fun u : Fin 1 → ℕ ↦ fastGrowingHierarchy 2 (u 0)) := .fgh le_rfl
  refine InExtGrzegorczyk.limRec (n := 1) h0 h1 hg (fun _ ↦ by simp)
    (fun y xs ↦ by
      have h1_idx : Fin.cons (α := fun _ ↦ ℕ) y
          (Fin.snoc (α := fun _ ↦ ℕ) xs (y * xs 0)) 1 = xs 0 := rfl
      have h2_idx : Fin.cons (α := fun _ ↦ ℕ) y
          (Fin.snoc (α := fun _ ↦ ℕ) xs (y * xs 0)) 2 = y * xs 0 := rfl
      change (y + 1) * xs 0 =
        Fin.cons (α := fun _ ↦ ℕ) y (Fin.snoc (α := fun _ ↦ ℕ) xs (y * xs 0)) 1 +
          Fin.cons (α := fun _ ↦ ℕ) y (Fin.snoc (α := fun _ ↦ ℕ) xs (y * xs 0)) 2
      rw [h1_idx, h2_idx, Nat.add_one_mul, add_comm])
    (fun v ↦ ?_)
  have hsup : Finset.univ.sup v = max (v 0) (v 1) := by
    apply le_antisymm
    · refine Finset.sup_le fun i _ ↦ ?_
      fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
    · exact max_le (Finset.le_sup (f := v) (Finset.mem_univ 0))
        (Finset.le_sup (f := v) (Finset.mem_univ 1))
  rw [hsup]
  exact mul_le_fastGrowingHierarchy_two (v 0) (v 1)

private lemma inExtGrzegorczyk_two_mul_fn {k : ℕ} {f₁ f₂ : (Fin k → ℕ) → ℕ}
    (h₁ : InExtGrzegorczyk 2 f₁) (h₂ : InExtGrzegorczyk 2 f₂) :
    InExtGrzegorczyk 2 (fun v ↦ f₁ v * f₂ v) := by
  let hs : Fin 2 → (Fin k → ℕ) → ℕ := fun i ↦ if i.1 = 0 then f₁ else f₂
  have hcomp := InExtGrzegorczyk.comp (α := 2) (hs := hs) inExtGrzegorczyk_two_mul_bin fun i ↦ by
    fin_cases i <;> simp [hs, h₁, h₂]
  simpa [hs] using hcomp

/-- Every univariate polynomial $p \in \mathbb{N}[X]$ defines an arithmetic function in
$\mathscr{F}_2$. -/
theorem inExtGrzegorczyk_two_eval_poly (p : Polynomial ℕ) :
    InExtGrzegorczyk 2 (fun v : Fin 1 → ℕ ↦ p.eval (v 0)) := by
  have h2eps : (2 : Ordinal.{0}) < Ordinal.epsilon 0 := Ordinal.natCast_lt_epsilon 2 0
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simpa only [Polynomial.eval_add] using inExtGrzegorczyk_add_fn ihp ihq
  | monomial n a =>
    have hpow : ∀ d : ℕ, InExtGrzegorczyk 2 (fun v : Fin 1 → ℕ ↦ (v 0) ^ d) := by
      intro d
      induction d with
      | zero => simpa using inExtGrzegorczyk_const h2eps (k := 1) 1
      | succ d ihd =>
        simpa only [pow_succ] using inExtGrzegorczyk_two_mul_fn ihd (.proj 0)
    simpa only [Polynomial.eval_monomial] using
      inExtGrzegorczyk_two_mul_fn (inExtGrzegorczyk_const h2eps (k := 1) a) (hpow n)

/-- Fast-growing decision class $\mathbf{F}_{\mathrm{ord}}$ over a finite-alphabet encoding `ea`,
consisting of languages decided in multi-stack deterministic time $O(F_{\mathrm{ord}} \circ h)$ for
some monotone $h \in \mathscr{F}_{<\mathrm{ord}}$. -/
def InFastGrowingClass {α αΓ : Type} (ea : α → List αΓ) (ord : Ordinal.{0}) (L : Set α) :
    Prop :=
  ∃ (c : ℕ) (h : (Fin 1 → ℕ) → ℕ),
    InExtGrzegorczykLt ord h ∧ Monotone (fun n ↦ h (fun _ ↦ n)) ∧
      InDTIME ea (fun n ↦ c * fastGrowingHierarchy ord (h (fun _ ↦ n)) + c) L

@[simp]
theorem inFastGrowingClass_iff {α αΓ : Type} {ea : α → List αΓ} {ord : Ordinal.{0}} {L : Set α} :
    InFastGrowingClass ea ord L ↔
      ∃ (c : ℕ) (h : (Fin 1 → ℕ) → ℕ),
        InExtGrzegorczykLt ord h ∧ Monotone (fun n ↦ h (fun _ ↦ n)) ∧
          InDTIME ea (fun n ↦ c * fastGrowingHierarchy ord (h (fun _ ↦ n)) + c) L := Iff.rfl

/-- Many-one reducibility in monotone $\mathscr{F}_{<\mathrm{ord}}$-time between encoded decision
problems. -/
def FastGrowingManyOneReducible (ord : Ordinal.{0}) {α β αΓ βΓ : Type}
    (ea : α → List αΓ) (eb : β → List βΓ) (L₁ : Set α) (L₂ : Set β) : Prop :=
  ∃ f : α → β,
    (∃ h : (Fin 1 → ℕ) → ℕ, InExtGrzegorczykLt ord h ∧ Monotone (fun n ↦ h (fun _ ↦ n)) ∧
      ComputableInTime ea eb (fun n ↦ h (fun _ ↦ n)) f) ∧
    ∀ x, x ∈ L₁ ↔ f x ∈ L₂

@[simp]
theorem fastGrowingManyOneReducible_iff {ord : Ordinal.{0}} {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {L₁ : Set α} {L₂ : Set β} :
    FastGrowingManyOneReducible ord ea eb L₁ L₂ ↔
      ∃ f : α → β,
        (∃ h : (Fin 1 → ℕ) → ℕ, InExtGrzegorczykLt ord h ∧ Monotone (fun n ↦ h (fun _ ↦ n)) ∧
          ComputableInTime ea eb (fun n ↦ h (fun _ ↦ n)) f) ∧
        ∀ x, x ∈ L₁ ↔ f x ∈ L₂ := Iff.rfl

/-- $\mathbf{F}_{\mathrm{ord}}$-hardness relative to encoding `ea`: every binary language in
$\mathbf{F}_{\mathrm{ord}}$ reduces to `L` in $\mathscr{F}_{<\mathrm{ord}}$-time. -/
def IsFastGrowingHard (ord : Ordinal.{0}) {α αΓ : Type} (ea : α → List αΓ) (L : Set α) : Prop :=
  ∀ L' : Set (List Bool), InFastGrowingClass (id : List Bool → List Bool) ord L' →
    FastGrowingManyOneReducible ord (id : List Bool → List Bool) ea L' L

@[simp]
theorem isFastGrowingHard_iff {ord : Ordinal.{0}} {α αΓ : Type} {ea : α → List αΓ} {L : Set α} :
    IsFastGrowingHard ord ea L ↔
      ∀ L' : Set (List Bool), InFastGrowingClass (id : List Bool → List Bool) ord L' →
        FastGrowingManyOneReducible ord (id : List Bool → List Bool) ea L' L := Iff.rfl

/-- $\mathbf{F}_{\mathrm{ord}}$-completeness relative to `ea`: membership in
`InFastGrowingClass ea ord` together with `IsFastGrowingHard ord ea`. -/
def IsFastGrowingComplete (ord : Ordinal.{0}) {α αΓ : Type} (ea : α → List αΓ) (L : Set α) :
    Prop :=
  InFastGrowingClass ea ord L ∧ IsFastGrowingHard ord ea L

@[simp]
theorem isFastGrowingComplete_iff {ord : Ordinal.{0}} {α αΓ : Type} {ea : α → List αΓ}
    {L : Set α} :
    IsFastGrowingComplete ord ea L ↔ InFastGrowingClass ea ord L ∧ IsFastGrowingHard ord ea L :=
  Iff.rfl

/-- Non-elementary decision class $\mathbf{TOWER} = \mathbf{F}_3$. -/
abbrev InTowerClass {α αΓ : Type} (ea : α → List αΓ) (L : Set α) : Prop :=
  InFastGrowingClass ea 3 L

/-- Ackermannian decision class $\mathbf{ACK} = \mathbf{F}_\omega$. -/
abbrev InAckermannClass {α αΓ : Type} (ea : α → List αΓ) (L : Set α) : Prop :=
  InFastGrowingClass ea ω L

/-- $\mathbf{ACK}$-hardness ($\mathbf{F}_\omega$-hardness). -/
abbrev IsAckermannHard {α αΓ : Type} (ea : α → List αΓ) (L : Set α) : Prop :=
  IsFastGrowingHard ω ea L

/-- $\mathbf{ACK}$-completeness ($\mathbf{F}_\omega$-completeness). -/
abbrev IsAckermannComplete {α αΓ : Type} (ea : α → List αΓ) (L : Set α) : Prop :=
  IsFastGrowingComplete ω ea L

/-- Hyper-Ackermannian decision class $\mathbf{HACK} = \mathbf{F}_{\omega^\omega}$. -/
abbrev InHyperAckermannClass {α αΓ : Type} (ea : α → List αΓ) (L : Set α) : Prop :=
  InFastGrowingClass ea (ω ^ ω) L

/-- $\mathbf{HACK}$-hardness ($\mathbf{F}_{\omega^\omega}$-hardness). -/
abbrev IsHyperAckermannHard {α αΓ : Type} (ea : α → List αΓ) (L : Set α) : Prop :=
  IsFastGrowingHard (ω ^ ω) ea L

/-- $\mathbf{HACK}$-completeness ($\mathbf{F}_{\omega^\omega}$-completeness). -/
abbrev IsHyperAckermannComplete {α αΓ : Type} (ea : α → List αΓ) (L : Set α) : Prop :=
  IsFastGrowingComplete (ω ^ ω) ea L

/-- Every polynomial-time many-one reduction is an $\mathscr{F}_{<\mathrm{ord}}$-time many-one
reduction for every ordinal $\mathrm{ord} > 2$. -/
theorem FastGrowingManyOneReducible.of_polyTimeManyOneReducible {ord : Ordinal.{0}}
    (hord : (2 : Ordinal.{0}) < ord) {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {L₁ : Set α} {L₂ : Set β}
    (hred : PolyTimeManyOneReducible ea eb L₁ L₂) :
    FastGrowingManyOneReducible ord ea eb L₁ L₂ := by
  rcases hred with ⟨f, hfP, hfL⟩
  rcases computableInPolyTime_iff_exists_poly.mp hfP with ⟨p, hp⟩
  exact ⟨f, ⟨fun v ↦ p.eval (v 0), ⟨2, hord, inExtGrzegorczyk_two_eval_poly p⟩,
    fun _ _ h ↦ p.monotone_eval_nat h, hp⟩, hfL⟩

/-- Reflexivity of $\mathscr{F}_{<\mathrm{ord}}$-time many-one reducibility for $\mathrm{ord} > 2$
over a finite alphabet. -/
theorem FastGrowingManyOneReducible.refl {ord : Ordinal.{0}} (hord : (2 : Ordinal.{0}) < ord)
    {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) (L : Set α) :
    FastGrowingManyOneReducible ord ea ea L L :=
  .of_polyTimeManyOneReducible hord (PolyTimeManyOneReducible.refl ea L)

/-- Transitivity of $\mathscr{F}_{<\mathrm{ord}}$-time many-one reducibility for
$2 < \mathrm{ord} < \varepsilon_0$. -/
theorem FastGrowingManyOneReducible.trans {ord : Ordinal.{0}} (hord : (2 : Ordinal.{0}) < ord)
    (heps : ord < Ordinal.epsilon 0) {α β γ αΓ βΓ γΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
    {L₁ : Set α} {L₂ : Set β} {L₃ : Set γ}
    (h₁₂ : FastGrowingManyOneReducible ord ea eb L₁ L₂)
    (h₂₃ : FastGrowingManyOneReducible ord eb ec L₂ L₃) :
    FastGrowingManyOneReducible ord ea ec L₁ L₃ := by
  rcases h₁₂ with ⟨f, ⟨h₁, ⟨β₁, hβ₁, hh₁⟩, hmono₁, hfT⟩, hfL⟩
  rcases h₂₃ with ⟨g, ⟨h₂, ⟨β₂, hβ₂, hh₂⟩, hmono₂, hgT⟩, hgL⟩
  rcases computableInTime_iff_exists_time_eq.mp hfT with ⟨Mf, hMf_eq⟩
  rcases computableInTime_iff_exists_time_eq.mp hgT with ⟨Mg, hMg_eq⟩
  have hmono_Mg : Monotone Mg.time := by rw [hMg_eq]; exact hmono₂
  let Mc := Mf.comp Mg hmono_Mg
  let β : Ordinal.{0} := max (max β₁ β₂) 2
  have hβ_lt : β < ord := max_lt (max_lt hβ₁ hβ₂) hord
  have hβ_eps : β < Ordinal.epsilon 0 := hβ_lt.trans heps
  have h2_le_β : (2 : Ordinal.{0}) ≤ β := le_max_right _ _
  have hh₁_β : InExtGrzegorczyk β h₁ := hh₁.mono ((le_max_left β₁ β₂).trans (le_max_left _ 2))
  have hh₂_β : InExtGrzegorczyk β h₂ := hh₂.mono ((le_max_right β₁ β₂).trans (le_max_left _ 2))
  let k₁ : ℕ := Mf.tm.stepPushBound
  let Bfn (v : Fin 1 → ℕ) : ℕ := v 0 + h₁ v * k₁
  have hBfn : InExtGrzegorczyk β Bfn := by
    have hk₁ : InExtGrzegorczyk β (fun _ : Fin 1 → ℕ ↦ k₁) := inExtGrzegorczyk_const hβ_eps k₁
    have hmul : InExtGrzegorczyk β (fun v : Fin 1 → ℕ ↦ h₁ v * k₁) := by
      let hs : Fin 2 → (Fin 1 → ℕ) → ℕ := fun i ↦ if i.1 = 0 then h₁ else fun _ ↦ k₁
      have hc := InExtGrzegorczyk.comp (α := β) (hs := hs)
        (inExtGrzegorczyk_two_mul_bin.mono h2_le_β) fun i ↦ by fin_cases i <;> simp [hs, hh₁_β, hk₁]
      simpa [hs] using hc
    exact inExtGrzegorczyk_add_fn (.proj 0) hmul
  let Htot (v : Fin 1 → ℕ) : ℕ :=
    h₁ v + (Bfn v + Bfn v) + 2 + h₂ (fun _ ↦ Bfn v)
  have hHtot : InExtGrzegorczyk β Htot := by
    have h2c : InExtGrzegorczyk β (fun _ : Fin 1 → ℕ ↦ 2) := inExtGrzegorczyk_const hβ_eps 2
    have hcomp₂ : InExtGrzegorczyk β (fun v : Fin 1 → ℕ ↦ h₂ (fun _ ↦ Bfn v)) :=
      InExtGrzegorczyk.comp hh₂_β (fun _ ↦ hBfn)
    exact inExtGrzegorczyk_add_fn
      (inExtGrzegorczyk_add_fn (inExtGrzegorczyk_add_fn hh₁_β (inExtGrzegorczyk_add_fn hBfn hBfn))
        h2c) hcomp₂
  have hHmono : Monotone (fun n ↦ Htot (fun _ ↦ n)) := by
    intro n₁ n₂ hn
    have h1 : h₁ (fun _ ↦ n₁) ≤ h₁ (fun _ ↦ n₂) := hmono₁ hn
    have hB : Bfn (fun _ ↦ n₁) ≤ Bfn (fun _ ↦ n₂) :=
      Nat.add_le_add hn (Nat.mul_le_mul_right k₁ h1)
    have h2 : h₂ (fun _ ↦ Bfn (fun _ ↦ n₁)) ≤ h₂ (fun _ ↦ Bfn (fun _ ↦ n₂)) := hmono₂ hB
    dsimp only [Htot]
    omega
  refine ⟨g ∘ f, ⟨Htot, ⟨β, hβ_lt, hHtot⟩, hHmono, ⟨Mc, fun n ↦ ?_⟩⟩,
    fun x ↦ (hfL x).trans (hgL (f x))⟩
  dsimp only [Mc, TM2ComputableInTime.comp, Htot, Bfn, k₁]
  rw [hMf_eq, hMg_eq]
  dsimp only
  omega

/-- Upward transfer of $\mathbf{F}_{\mathrm{ord}}$-hardness along $\mathscr{F}_{<\mathrm{ord}}$-time
many-one reductions across arbitrary finite-alphabet encodings. -/
theorem IsFastGrowingHard.of_fastGrowingManyOneReducible {ord : Ordinal.{0}}
    (hord : (2 : Ordinal.{0}) < ord) (heps : ord < Ordinal.epsilon 0)
    {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {L₁ : Set α} {L₂ : Set β}
    (hhard : IsFastGrowingHard ord ea L₁) (hred : FastGrowingManyOneReducible ord ea eb L₁ L₂) :
    IsFastGrowingHard ord eb L₂ :=
  fun L' hL' ↦ (hhard L' hL').trans hord heps hred

/-- Upward transfer of $\mathbf{F}_{\mathrm{ord}}$-hardness along polynomial-time many-one
reductions across arbitrary finite-alphabet encodings. -/
theorem IsFastGrowingHard.of_polyTimeManyOneReducible {ord : Ordinal.{0}}
    (hord : (2 : Ordinal.{0}) < ord) (heps : ord < Ordinal.epsilon 0)
    {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {L₁ : Set α} {L₂ : Set β}
    (hhard : IsFastGrowingHard ord ea L₁) (hred : PolyTimeManyOneReducible ea eb L₁ L₂) :
    IsFastGrowingHard ord eb L₂ :=
  hhard.of_fastGrowingManyOneReducible hord heps (.of_polyTimeManyOneReducible hord hred)

/-- Upward transfer of $\mathbf{ACK}$-hardness along polynomial-time many-one reductions. -/
theorem IsAckermannHard.of_polyTimeManyOneReducible {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {L₁ : Set α} {L₂ : Set β}
    (hhard : IsAckermannHard ea L₁) (hred : PolyTimeManyOneReducible ea eb L₁ L₂) :
    IsAckermannHard eb L₂ :=
  IsFastGrowingHard.of_polyTimeManyOneReducible (Ordinal.natCast_lt_omega0 2)
    (Ordinal.omega0_lt_epsilon 0) hhard hred

/-- Upward transfer of $\mathbf{HACK}$-hardness along polynomial-time many-one reductions. -/
theorem IsHyperAckermannHard.of_polyTimeManyOneReducible {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {L₁ : Set α} {L₂ : Set β}
    (hhard : IsHyperAckermannHard ea L₁) (hred : PolyTimeManyOneReducible ea eb L₁ L₂) :
    IsHyperAckermannHard eb L₂ := by
  have h2 : (2 : Ordinal.{0}) < ω ^ ω :=
    (Ordinal.natCast_lt_omega0 2).trans_le
      (Ordinal.right_le_opow ω Ordinal.one_lt_omega0)
  have heps : (ω ^ ω : Ordinal.{0}) < Ordinal.epsilon 0 := by
    simpa only [Ordinal.omega0_opow_epsilon] using
      (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono (Ordinal.omega0_lt_epsilon 0)
  exact IsFastGrowingHard.of_polyTimeManyOneReducible h2 heps hhard hred

/-- The empty set belongs to $\mathbf{F}_{\mathrm{ord}}$ ($\mathrm{ord} > 0$) over any finite
alphabet. -/
theorem InFastGrowingClass.empty {ord : Ordinal.{0}} (hpos : 0 < ord)
    (heps : ord < Ordinal.epsilon 0) {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) :
    InFastGrowingClass ea ord (∅ : Set α) := by
  let _ := Fintype.ofFinite αΓ
  let hM := constComputableInPolyTime ea encodeBool false
  refine ⟨2, fun v ↦ v 0, ⟨0, hpos, .proj 0⟩, fun _ _ h ↦ h,
    fun _ ↦ false, fun _ ↦ by simp, ⟨hM.toTM2ComputableInTime, fun n ↦ ?_⟩⟩
  have hlt := lt_fastGrowingHierarchy heps n
  have htime : hM.toTM2ComputableInTime.time n = n + 2 := by
    simp [hM, TM2ComputableInPolyTime.toTM2ComputableInTime]
  rw [htime]
  dsimp only
  omega

/-- The universal set belongs to $\mathbf{F}_{\mathrm{ord}}$ ($\mathrm{ord} > 0$) over any finite
alphabet. -/
theorem InFastGrowingClass.univ {ord : Ordinal.{0}} (hpos : 0 < ord)
    (heps : ord < Ordinal.epsilon 0) {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) :
    InFastGrowingClass ea ord (Set.univ : Set α) := by
  let _ := Fintype.ofFinite αΓ
  let hM := constComputableInPolyTime ea encodeBool true
  refine ⟨2, fun v ↦ v 0, ⟨0, hpos, .proj 0⟩, fun _ _ h ↦ h,
    fun _ ↦ true, fun _ ↦ by simp, ⟨hM.toTM2ComputableInTime, fun n ↦ ?_⟩⟩
  have hlt := lt_fastGrowingHierarchy heps n
  have htime : hM.toTM2ComputableInTime.time n = n + 2 := by
    simp [hM, TM2ComputableInPolyTime.toTM2ComputableInTime]
  rw [htime]
  dsimp only
  omega

private noncomputable def notBoolInOneStep :
    TM2ComputableInTime encodeBool encodeBool Bool.not where
  tm :=
    { K := Bool, k₀ := false, k₁ := true, Γ := fun _ ↦ Bool, Λ := Unit, main := (),
      σ := Option Bool, initialState := none,
      m := fun () ↦ .pop false (fun _ o ↦ o)
        (.push true (fun s ↦ !(s.getD false)) (.load (fun _ ↦ none) .halt)) }
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := fun _ ↦ 1
  outputsFun b :=
    { steps := 1
      evals_in_steps := congrArg some (cfg_ext rfl rfl fun k ↦ by cases k <;> cases b <;> rfl)
      steps_le_m := le_rfl }

/-- Closure of $\mathbf{F}_{\mathrm{ord}}$ ($\mathrm{ord} < \varepsilon_0$) under set
complement. -/
theorem InFastGrowingClass.compl {ord : Ordinal.{0}} (heps : ord < Ordinal.epsilon 0)
    {α αΓ : Type} {ea : α → List αΓ} {L : Set α} (hL : InFastGrowingClass ea ord L) :
    InFastGrowingClass ea ord Lᶜ := by
  rcases hL with ⟨c, h, ⟨β, hβ, hh⟩, hmono, d, hdL, hdT⟩
  rcases computableInTime_iff_exists_time_eq.mp hdT with ⟨Md, hMd⟩
  let Mnot := notBoolInOneStep
  have hnot_time : ∀ m, Mnot.time m = 1 := fun _ ↦ rfl
  have hmono_not : Monotone Mnot.time := fun _ _ _ ↦ le_rfl
  let Mc := Md.comp Mnot hmono_not
  let k₁ : ℕ := Md.tm.stepPushBound
  let h' (v : Fin 1 → ℕ) : ℕ := h v + v 0
  have hh' : InExtGrzegorczyk β h' := inExtGrzegorczyk_add_fn hh (.proj 0)
  have hmono' : Monotone (fun n ↦ h' (fun _ ↦ n)) :=
    fun _ _ hn ↦ Nat.add_le_add (hmono hn) hn
  refine ⟨(2 * k₁ + 1) * c + 2, h', ⟨β, hβ, hh'⟩, hmono', Bool.not ∘ d,
    fun x ↦ by simp [Set.mem_compl_iff, hdL x], ⟨Mc, fun n ↦ ?_⟩⟩
  have hle_F : fastGrowingHierarchy ord (h (fun _ ↦ n)) ≤
      fastGrowingHierarchy ord (h' (fun _ ↦ n)) :=
    (strictMono_fastGrowingHierarchy heps).monotone (Nat.le_add_right _ n)
  have hn_lt : n < fastGrowingHierarchy ord (h' (fun _ ↦ n)) :=
    (Nat.le_add_left n _).trans_lt (lt_fastGrowingHierarchy heps (h' (fun _ ↦ n)))
  have hMc_t : Mc.time n = Md.time n + 2 * (n + Md.time n * k₁) + 2 + 1 := by
    dsimp only [Mc, TM2ComputableInTime.comp, k₁]
    rw [hnot_time]
  rw [hMc_t, hMd]
  dsimp only
  have hmul_F : c * fastGrowingHierarchy ord (h (fun _ ↦ n)) ≤
      c * fastGrowingHierarchy ord (h' (fun _ ↦ n)) :=
    Nat.mul_le_mul_left c hle_F
  have hmul_k : (c * fastGrowingHierarchy ord (h (fun _ ↦ n)) + c) * k₁ ≤
      k₁ * c * fastGrowingHierarchy ord (h' (fun _ ↦ n)) + k₁ * c := by
    calc
      (c * fastGrowingHierarchy ord (h (fun _ ↦ n)) + c) * k₁
          ≤ (c * fastGrowingHierarchy ord (h' (fun _ ↦ n)) + c) * k₁ :=
            Nat.mul_le_mul_right _ (Nat.add_le_add_right hmul_F c)
      _ = k₁ * c * fastGrowingHierarchy ord (h' (fun _ ↦ n)) + k₁ * c := by ring
  have hlin : ((2 * k₁ + 1) * c + 2) * fastGrowingHierarchy ord (h' (fun _ ↦ n)) =
      2 * (k₁ * c * fastGrowingHierarchy ord (h' (fun _ ↦ n))) +
        c * fastGrowingHierarchy ord (h' (fun _ ↦ n)) +
        2 * fastGrowingHierarchy ord (h' (fun _ ↦ n)) := by ring
  have hconst : (2 * k₁ + 1) * c + 2 = 2 * (k₁ * c) + c + 2 := by ring
  omega

/-- Downward closure of $\mathbf{F}_{\mathrm{ord}}$ ($2 < \mathrm{ord} < \varepsilon_0$) under
polynomial-time many-one reductions. -/
theorem InFastGrowingClass.of_polyTimeManyOneReducible {ord : Ordinal.{0}}
    (hord : (2 : Ordinal.{0}) < ord) (heps : ord < Ordinal.epsilon 0)
    {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {L₁ : Set α} {L₂ : Set β}
    (hred : PolyTimeManyOneReducible ea eb L₁ L₂) (h₂ : InFastGrowingClass eb ord L₂) :
    InFastGrowingClass ea ord L₁ := by
  rcases hred with ⟨f, hfP, hfL⟩
  rcases computableInPolyTime_iff.mp hfP with ⟨Mf⟩
  rcases h₂ with ⟨c, h, ⟨β, hβ, hh⟩, hmono, d, hdL, hdT⟩
  rcases computableInTime_iff_exists_time_eq.mp hdT with ⟨Md, hMd⟩
  have hmono_Md : Monotone Md.time := by
    rw [hMd]
    intro m₁ m₂ hm
    have hF := (strictMono_fastGrowingHierarchy heps).monotone (hmono hm)
    exact Nat.add_le_add_right (Nat.mul_le_mul_left c hF) c
  let Mc := Mf.toTM2ComputableInTime.comp Md hmono_Md
  let B₁ : Polynomial ℕ := Mf.outputBoundPoly
  let Pfx : Polynomial ℕ := Mf.time + Polynomial.C 2 * B₁ + Polynomial.C 2
  let β' : Ordinal.{0} := max β 2
  have hβ'_lt : β' < ord := max_lt hβ hord
  have hB₁_grz : InExtGrzegorczyk β' (fun v : Fin 1 → ℕ ↦ B₁.eval (v 0)) :=
    (inExtGrzegorczyk_two_eval_poly B₁).mono (le_max_right β 2)
  have hPfx_grz : InExtGrzegorczyk β' (fun v : Fin 1 → ℕ ↦ Pfx.eval (v 0)) :=
    (inExtGrzegorczyk_two_eval_poly Pfx).mono (le_max_right β 2)
  let h' (v : Fin 1 → ℕ) : ℕ := h (fun _ ↦ B₁.eval (v 0)) + Pfx.eval (v 0)
  have hh' : InExtGrzegorczyk β' h' :=
    inExtGrzegorczyk_add_fn (InExtGrzegorczyk.comp (hh.mono (le_max_left β 2)) (fun _ ↦ hB₁_grz))
      hPfx_grz
  have hmono' : Monotone (fun n ↦ h' (fun _ ↦ n)) :=
    fun _ _ hn ↦ Nat.add_le_add (hmono (B₁.monotone_eval_nat hn)) (Pfx.monotone_eval_nat hn)
  refine ⟨c + 1, h', ⟨β', hβ'_lt, hh'⟩, hmono', d ∘ f,
    fun x ↦ (hfL x).trans (hdL (f x)), ⟨Mc, fun n ↦ ?_⟩⟩
  have hF_le : fastGrowingHierarchy ord (h (fun _ ↦ B₁.eval n)) ≤
      fastGrowingHierarchy ord (h' (fun _ ↦ n)) :=
    (strictMono_fastGrowingHierarchy heps).monotone (Nat.le_add_right _ _)
  have hPfx_lt : Pfx.eval n < fastGrowingHierarchy ord (h' (fun _ ↦ n)) :=
    (Nat.le_add_left _ _).trans_lt (lt_fastGrowingHierarchy heps (h' (fun _ ↦ n)))
  have hB₁_eq : n + Mf.time.eval n * Mf.tm.stepPushBound = B₁.eval n := by
    simp [B₁, mul_comm]
  have hPfx_eq : Mf.time.eval n + 2 * B₁.eval n + 2 = Pfx.eval n := by
    simp [Pfx]
  dsimp only [Mc, TM2ComputableInTime.comp]
  have hMc_t : Mc.time n = Pfx.eval n + Md.time (B₁.eval n) := by
    dsimp only [Mc, TM2ComputableInTime.comp, TM2ComputableInPolyTime.toTM2ComputableInTime]
    rw [hB₁_eq, hPfx_eq]
  change Mc.time n ≤ (c + 1) * fastGrowingHierarchy ord (h' (fun _ ↦ n)) + (c + 1)
  rw [hMc_t, hMd]
  dsimp only
  have hmul : c * fastGrowingHierarchy ord (h (fun _ ↦ B₁.eval n)) ≤
      c * fastGrowingHierarchy ord (h' (fun _ ↦ n)) :=
    Nat.mul_le_mul_left c hF_le
  have hexp : (c + 1) * fastGrowingHierarchy ord (h' (fun _ ↦ n)) =
      c * fastGrowingHierarchy ord (h' (fun _ ↦ n)) +
        fastGrowingHierarchy ord (h' (fun _ ↦ n)) := Nat.add_one_mul _ _
  omega

end Computability

namespace Order

/-- Normed-WQO length-function bound $\mathbf{Q} \sqsubseteq \mathbf{F}^\star_\alpha$: for every
control function $f \in \mathscr{F}_{<\alpha}$, the controlled bad-sequence length function
`Order.badSeqLength Q f` is eventually upper bounded by a function in
`Computability.InFastGrowingOneApp α`. -/
def IsFGBoundedNWQO (Q : Type*) [NormedQuasiOrder Q] (α : Ordinal.{0}) : Prop :=
  ∀ f : ℕ → ℕ, IsControlFunction f →
    Computability.InExtGrzegorczykLt α (fun v : Fin 1 → ℕ ↦ f (v 0)) →
    ∃ g : ℕ → ℕ, Computability.InFastGrowingOneApp α g ∧
      Computability.EventuallyBoundedBy (fun v : Fin 1 → ℕ ↦ badSeqLength Q f (v 0)) g

@[simp]
theorem isFGBoundedNWQO_iff {Q : Type*} [NormedQuasiOrder Q] {α : Ordinal.{0}} :
    IsFGBoundedNWQO Q α ↔
      ∀ f : ℕ → ℕ, IsControlFunction f →
        Computability.InExtGrzegorczykLt α (fun v : Fin 1 → ℕ ↦ f (v 0)) →
        ∃ g : ℕ → ℕ, Computability.InFastGrowingOneApp α g ∧
          Computability.EventuallyBoundedBy (fun v : Fin 1 → ℕ ↦ badSeqLength Q f (v 0)) g :=
  Iff.rfl

/-- Strong reflections into a normed well-quasi-order transfer $\mathbf{Q} \sqsubseteq
\mathbf{F}^\star_\alpha$ downward to the domain. -/
theorem IsStrongReflection.isFGBoundedNWQO {P Q : Type*} [NormedQuasiOrder P] [NormedQuasiOrder Q]
    [WellQuasiOrderedLE Q] {φ : P → Q} (hφ : IsStrongReflection φ) {α : Ordinal.{0}}
    (hQ : IsFGBoundedNWQO Q α) : IsFGBoundedNWQO P α := by
  intro f hf hfg
  obtain ⟨g, hg, M, hM⟩ := hQ f hf hfg
  refine ⟨g, hg, M, fun v hv ↦ ?_⟩
  exact (hφ.badSeqLength_le f (v 0)).trans (hM v hv)

end Order
