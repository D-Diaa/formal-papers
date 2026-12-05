module

public import PaperLib.Combinatorics.GraphMinor.NiceTreeDecomp
public import PaperLib.Combinatorics.SimpleGraph.KTree
public import PaperLib.Computability.ParameterizedComplexity.KernelizationVertexCover.VertexCoverKernels
public import Mathlib.Computability.RE

import PaperLib.Combinatorics.GraphMinor.Treewidth
import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination
import PaperLib.Computability.Complexity.KarpReduction.Simulation
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Ring.Parity
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Computability.Primrec.List
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.WithBot
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Graph.Matching.Capacitated
import TauCeti.Combinatorics.Graph.VertexCover.SimpleGraph

/-!
# Parameterized Kernelization, Crown & Nemhauser–Trotter Reductions, and Treewidth DP

Formalizes under standard Lean axioms: (1) `FPT ↔ Decidable + Kernel`
(`Computability.isFPT_iff_decidableWithComputableKernel`); (2) finite bipartite König–Egerváry
(`SimpleGraph.exists_bipartite_konigEgervary`), the Crown Lemma
(`SimpleGraph.exists_isCrownDecomposition_of_card_neighbor_lt`), and the unified Buss `k^2 + k`
and Nemhauser–Trotter `2k` vertex-cover kernelization bundle
(`Computability.vertexCover_bussKernel_nemhauserTrotter2k`,
`Computability.vertexCover_crownReduction_fpt_witness`); and (3) treewidth edge bounds, `k`-trees,
and exact `WithBot ℕ` independent-set DP on nice tree decompositions
(`SimpleGraph.niceTreeDecomposition_kTree_edgeUpperBound`).
-/

public section

namespace Computability

/-! ## Section 1: Parameterized Kernelization and `FPT ↔ Decidable + Kernel` -/

/-- `L : Set α` is TM2-decidable relative to `ea` if its indicator is `TM2Computable`. -/
def IsTM2Decidable {α αΓ : Type} (ea : α → List αΓ) (L : Set α) : Prop :=
  ∃ d : α → Bool, (∀ x, x ∈ L ↔ d x = true) ∧
    Nonempty (Turing.TM2Computable ea Computability.encodeBool d)

/-- Definitional unfolding of `IsTM2Decidable`. -/
lemma isTM2Decidable_def {α αΓ : Type} (ea : α → List αΓ) (L : Set α) :
    IsTM2Decidable ea L = (∃ d : α → Bool, (∀ x, x ∈ L ↔ d x = true) ∧
      Nonempty (Turing.TM2Computable ea Computability.encodeBool d)) := by rfl

/-- Equivalence characterization of `IsTM2Decidable`. -/
@[simp, grind =] lemma isTM2Decidable_iff {α αΓ : Type} {ea : α → List αΓ} {L : Set α} :
    IsTM2Decidable ea L ↔ ∃ d : α → Bool, (∀ x, x ∈ L ↔ d x = true) ∧
      Nonempty (Turing.TM2Computable ea Computability.encodeBool d) := by rfl

/-- Every `IsTM2Decidable` language with computable encoding `ea` is `ComputablePred (· ∈ L)`. -/
theorem IsTM2Decidable.computablePred {α αΓ : Type} [Primcodable α] [Primcodable αΓ]
    {ea : α → List αΓ} {L : Set α} (hea : Computable ea) (hL : IsTM2Decidable ea L) :
    ComputablePred (· ∈ L) := by
  classical
  rcases hL with ⟨d, hd, ⟨M⟩⟩; have hdec : Computable Computability.decodeBool :=
    (Primrec.option_casesOn Primrec.list_head? (Primrec.const false) Primrec.snd.to₂).to_comp.of_eq
      fun bs ↦ by cases bs <;> rfl
  refine Computable.computablePred
    ((M.computable_of_encoding hea hdec Computability.decode_encodeBool).of_eq fun x ↦ ?_)
  by_cases hx : x ∈ L <;> [simp [hx, (hd x).mp hx];
    simp [hx, Bool.eq_false_iff.mpr fun h ↦ hx ((hd x).mpr h)]]

/-- `(L, κ)` admits a polynomial-time computable kernel relative to `ea`. -/
def HasComputableKernel {α αΓ : Type} (ea : α → List αΓ) (κ : α → ℕ) (L : Set α) : Prop :=
  ∃ (K : α → α) (h : ℕ → ℕ), Computability.ComputableInPolyTime ea ea K ∧ Computable h ∧
    (∀ x, x ∈ L ↔ K x ∈ L) ∧ ∀ x, (ea (K x)).length ≤ h (κ x) ∧ κ (K x) ≤ h (κ x)

/-- Definitional unfolding of `HasComputableKernel`. -/
lemma hasComputableKernel_def {α αΓ : Type} (ea : α → List αΓ) (κ : α → ℕ) (L : Set α) :
    HasComputableKernel ea κ L = (∃ (K : α → α) (h : ℕ → ℕ),
      Computability.ComputableInPolyTime ea ea K ∧ Computable h ∧
      (∀ x, x ∈ L ↔ K x ∈ L) ∧ ∀ x, (ea (K x)).length ≤ h (κ x) ∧ κ (K x) ≤ h (κ x)) := by rfl

/-- Equivalence characterization of `HasComputableKernel`. -/
@[simp, grind =] lemma hasComputableKernel_iff {α αΓ : Type} {ea : α → List αΓ} {κ : α → ℕ}
    {L : Set α} : HasComputableKernel ea κ L ↔ ∃ (K : α → α) (h : ℕ → ℕ),
      Computability.ComputableInPolyTime ea ea K ∧ Computable h ∧
      (∀ x, x ∈ L ↔ K x ∈ L) ∧ ∀ x, (ea (K x)).length ≤ h (κ x) ∧ κ (K x) ≤ h (κ x) := by rfl

section KernelEquivHelpers
open Turing Computability StateTransition Function

private abbrev ClockΓ (tm : FinTM2) (αΓ : Type) : tm.K ⊕ Fin 4 → Type
  | .inl k => tm.Γ k | .inr 0 => αΓ ⊕ Unit | .inr 1 => tm.Γ tm.k₀
  | .inr 2 => Unit | .inr 3 => Bool

private abbrev ClockΛ (Λ : Type) (nK : ℕ) := Λ ⊕ Fin 5 ⊕ Fin nK

private abbrev Clockσ (σ αΓ : Type) := σ × Option (αΓ ⊕ Unit) × Bool

private def mkClockStk {tm : FinTM2} {αΓ : Type} (S : ∀ k, List (tm.Γ k)) (L₀ : List (αΓ ⊕ Unit))
    (L₁ : List (tm.Γ tm.k₀)) (L₂ : List Unit) (L₃ : List Bool) : ∀ k, List (ClockΓ tm αΓ k)
  | .inl k => S k | .inr 0 => L₀ | .inr 1 => L₁ | .inr 2 => L₂ | .inr 3 => L₃

private lemma update_mkClockStk_inl {tm : FinTM2} {αΓ : Type} [DecidableEq tm.K]
    (S : ∀ k, List (tm.Γ k)) (L₀ L₁ L₂ L₃) (k : tm.K) (xs : List (tm.Γ k)) :
    update (mkClockStk (tm := tm) (αΓ := αΓ) S L₀ L₁ L₂ L₃) (.inl k) xs =
      mkClockStk (update S k xs) L₀ L₁ L₂ L₃ := by
  funext j; rcases j with j | j
  · by_cases h : j = k
    · subst h; simp [mkClockStk]
    · rw [update_of_ne (Sum.inl_injective.ne h)]; simp [update_of_ne h, mkClockStk]
  · rw [update_of_ne (by simp)]; fin_cases j <;> rfl

private lemma update_mkClockStk_inr {tm : FinTM2} {αΓ : Type} [DecidableEq tm.K]
    (S : ∀ k, List (tm.Γ k)) (L₀ L₁ L₂ L₃) :
    (∀ xs, update (mkClockStk (tm := tm) (αΓ := αΓ) S L₀ L₁ L₂ L₃) (.inr 0) xs =
      mkClockStk S xs L₁ L₂ L₃) ∧ (∀ xs, update (mkClockStk (tm := tm) (αΓ := αΓ) S L₀ L₁ L₂ L₃)
        (.inr 1) xs = mkClockStk S L₀ xs L₂ L₃) ∧
    (∀ xs, update (mkClockStk (tm := tm) (αΓ := αΓ) S L₀ L₁ L₂ L₃) (.inr 2) xs =
      mkClockStk S L₀ L₁ xs L₃) ∧ (∀ xs, update (mkClockStk (tm := tm) (αΓ := αΓ) S L₀ L₁ L₂ L₃)
        (.inr 3) xs = mkClockStk S L₀ L₁ L₂ xs) := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩ <;> (funext j; rcases j with j | j <;>
    [(rw [update_of_ne (by simp)]; rfl); (fin_cases j <;> simp [mkClockStk])])

private def liftClockStmt {tm : FinTM2} {αΓ : Type} {nK : ℕ} :
    TM2.Stmt tm.Γ tm.Λ tm.σ → TM2.Stmt (ClockΓ tm αΓ) (ClockΛ tm.Λ nK) (Clockσ tm.σ αΓ)
  | .push k f q => .push (.inl k) (fun s ↦ f s.1) (liftClockStmt q)
  | .peek k f q => .peek (.inl k) (fun s o ↦ (f s.1 o, s.2)) (liftClockStmt q)
  | .pop k f q => .pop (.inl k) (fun s o ↦ (f s.1 o, s.2)) (liftClockStmt q)
  | .load a q => .load (fun s ↦ (a s.1, s.2)) (liftClockStmt q)
  | .branch c q₁ q₂ => .branch (fun s ↦ c s.1) (liftClockStmt q₁) (liftClockStmt q₂)
  | .goto l => .goto (fun s ↦ .inl (l s.1)) | .halt => .goto (fun _ ↦ .inr (.inl 2))

private lemma liftClockStmt_stepAux {tm : FinTM2} {αΓ : Type} {nK : ℕ}
    (q : TM2.Stmt tm.Γ tm.Λ tm.σ) (s : Clockσ tm.σ αΓ) (S : ∀ k, List (tm.Γ k)) (L₀ L₁ L₂ L₃) :
    let c := TM2.stepAux q s.1 S; TM2.stepAux (liftClockStmt (nK := nK) q) s
      (mkClockStk S L₀ L₁ L₂ L₃) = ⟨some (c.l.elim (.inr (.inl 2)) .inl), (c.var, s.2),
        mkClockStk c.stk L₀ L₁ L₂ L₃⟩ := by
  let _ := tm.kDecidableEq; induction q generalizing s S with
  | push _ _ _ ih | pop _ _ _ ih =>
    simpa [liftClockStmt, TM2.stepAux, mkClockStk, update_mkClockStk_inl] using ih _ _
  | peek _ _ _ ih | load _ _ ih => simpa [liftClockStmt, TM2.stepAux, mkClockStk] using ih _ S
  | branch c _ _ ih₁ ih₂ =>
    dsimp only [liftClockStmt, TM2.stepAux]; cases c s.1 <;> [exact ih₂ s S; exact ih₁ s S]
  | goto _ | halt => rfl

private lemma evals_one {σ : Type*} {f : σ → Option σ} {a : σ} {b : Option σ} (h : f a = b) :
    (flip bind f)^[1] (some a) = b := by simpa [flip] using h

private lemma evals_step_add {σ : Type*} {f : σ → Option σ} {a b : σ} {c : Option σ} {n : ℕ}
    (h1 : f a = some b) (h2 : (flip bind f)^[n] (some b) = c) :
    (flip bind f)^[n + 1] (some a) = c := by rw [iterate_succ_apply]; simpa [flip, h1] using h2

private lemma step_some_of_evals_lt {σ : Type*} {f : σ → Option σ} {a b c : σ} {j s : ℕ}
    (hjs : j < s) (hj : (flip bind f)^[j] (some a) = some b)
    (hs : (flip bind f)^[s] (some a) = some c) : (f b).isSome := by
  cases hfb : f b with | some _ => rfl | none =>
    have hnone : ∀ n, (flip bind f)^[n + 1] (some b) = none := fun n ↦ by
      rw [iterate_succ_apply]; change (flip bind f)^[n] (f b) = none; rw [hfb]
      induction n with | zero => rfl | succ _ ih => rw [iterate_succ_apply]; exact ih
    have h1 : (flip bind f)^[s] (some a) = (flip bind f)^[(s - j - 1) + 1] (some b) := by
      rw [← hj, ← iterate_add_apply]; congr 2; omega
    cases (hnone (s - j - 1)).symm.trans (h1.symm.trans hs)

private lemma tm2_empty_tape_eq {α αΓ : Type} {ea : α → List αΓ} {d : α → Bool}
    (Md : TM2Computable ea encodeBool d) (hE : IsEmpty (Md.tm.Γ Md.tm.k₀)) (x y : α) :
    (Md.outputsFun x).steps = (Md.outputsFun y).steps ∧ d x = d y := by
  have hnil : ∀ z : α, (ea z).map Md.inputAlphabet.invFun = [] := fun z ↦ by
    cases (ea z).map Md.inputAlphabet.invFun with | nil => rfl | cons a _ => exact hE.elim a
  have ho1 := (Md.outputsFun x).evals_in_steps; have ho2 := (Md.outputsFun y).evals_in_steps
  generalize (Md.outputsFun x).steps = s1 at ho1; generalize (Md.outputsFun y).steps = s2 at ho2
  rw [hnil] at ho1 ho2; have hseq : s1 = s2 := by
    by_contra hne; rcases Nat.lt_or_gt_of_ne hne with h | h <;>
      exact Bool.noConfusion (step_some_of_evals_lt h ‹_› ‹_›)
  subst hseq; refine ⟨rfl, ?_⟩
  have heq := congrFun (congrArg TM2.Cfg.stk (Option.some.inj (ho1.symm.trans ho2))) Md.tm.k₁
  simp only [haltList, ↓reduceDIte] at heq
  simpa [encodeBool] using congrArg (fun l ↦ l.head?.map Md.outputAlphabet.toFun) heq

private lemma evals_pop_clear {tm : FinTM2} (l lNext : tm.Λ) (k : tm.K)
    (f : tm.σ → Option (tm.Γ k) → tm.σ) (c : tm.σ → Bool)
    (hm : tm.m l = .pop k f (.branch c (.goto fun _ ↦ l) (.goto fun _ ↦ lNext)))
    (h1 : ∀ s a, c (f s (some a)) = true) (h0 : ∀ s, c (f s none) = false)
    (S : ∀ j, List (tm.Γ j)) (s : tm.σ) : let _ := tm.kDecidableEq; ∃ s',
      (flip bind tm.step)^[(S k).length + 1] (some ⟨some l, s, S⟩) =
        some ⟨some lNext, s', update S k []⟩ := by
  let _ := tm.kDecidableEq; generalize hxs : S k = xs; induction xs generalizing S s with
  | nil => exact ⟨f s none, evals_one <| by simp only [FinTM2.step, TM2.step, hm, TM2.stepAux, hxs,
      List.head?_nil, List.tail_nil, h0, Bool.cond_false]; rfl⟩
  | cons a xs ih =>
    obtain ⟨s', hs'⟩ := ih (update S k xs) (f s (some a)) (by simp)
    rw [List.length_cons, show xs.length + 1 + 1 = (xs.length + 1) + 1 by omega, update_idem] at *
    exact ⟨s', evals_step_add (b := ⟨some l, f s (some a), update S k xs⟩)
      (by simp only [FinTM2.step, TM2.step, hm, TM2.stepAux, hxs, List.head?_cons, List.tail_cons,
        h1, Bool.cond_true]; rfl) hs'⟩

private lemma tm2_clocked_run {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {d : α → Bool}
    (M : TM2Computable ea encodeBool d) (a₀ : M.tm.Γ M.tm.k₀) :
    ComputableInPolyTime (encodeProdList ea unaryUnit) (id : List Bool → List Bool)
      (fun p : α × ℕ ↦ if (M.outputsFun p.1).steps ≤ p.2 then encodeBool (d p.1) else []) := by
  let _ := M.tm.kDecidableEq; let _ := M.tm.kFin; let _ := M.tm.ΛFin; let _ := M.tm.σFin
  let _ := M.tm.Γk₀Fin; let _ := Fintype.ofFinite αΓ
  obtain ⟨eK⟩ := Fintype.truncEquivFin M.tm.K; set nK := Fintype.card M.tm.K
  let stk := mkClockStk (tm := M.tm) (αΓ := αΓ); let eS : ∀ k, List (M.tm.Γ k) := fun _ ↦ []
  let s₀ : Clockσ M.tm.σ αΓ := (M.tm.initialState, none, false)
  let decIn : Option (αΓ ⊕ Unit) → M.tm.Γ M.tm.k₀ :=
    fun o ↦ o.elim a₀ (Sum.elim M.inputAlphabet.invFun fun _ ↦ a₀)
  let cProg : ClockΛ M.tm.Λ nK →
      TM2.Stmt (ClockΓ M.tm αΓ) (ClockΛ M.tm.Λ nK) (Clockσ M.tm.σ αΓ)
    | .inl l => .pop (.inr 2) (fun s o ↦ (s.1, s.2.1, o.isSome))
        (.branch (fun s ↦ s.2.2) (liftClockStmt (M.tm.m l)) (.goto fun _ ↦ .inr (.inl 3)))
    | .inr (.inl 0) => .pop (.inr 0) (fun s o ↦ (s.1, o, false)) (.branch (fun s ↦ s.2.1.isSome)
        (.branch (fun s ↦ s.2.1.elim false (Sum.elim (fun _ ↦ true) (fun _ ↦ false)))
          (.push (.inr 1) (fun s ↦ decIn s.2.1) (.goto fun _ ↦ .inr (.inl 0)))
          (.push (.inr 2) (fun _ ↦ ()) (.goto fun _ ↦ .inr (.inl 0))))
        (.goto fun _ ↦ .inr (.inl 1)))
    | .inr (.inl 1) => .pop (.inr 1)
        (fun s o ↦ (s.1, o.map fun a ↦ .inl (M.inputAlphabet.toFun a), false))
        (.branch (fun s ↦ s.2.1.isSome)
          (.push (.inl M.tm.k₀) (fun s ↦ decIn s.2.1) (.goto fun _ ↦ .inr (.inl 1)))
          (.load (fun _ ↦ s₀) (.goto fun _ ↦ .inl M.tm.main)))
    | .inr (.inl 2) => .peek (.inl M.tm.k₁) (fun s o ↦ (s.1, s.2.1, o.elim false
        M.outputAlphabet.toFun)) (.push (.inr 3) (fun s ↦ s.2.2) (.goto fun _ ↦ .inr (.inl 3)))
    | .inr (.inl 3) => .pop (.inr 2) (fun s o ↦ (s.1, s.2.1, o.isSome))
        (.branch (fun s ↦ s.2.2) (.goto fun _ ↦ .inr (.inl 3))
          (.goto fun _ ↦ if h : 0 < nK then .inr (.inr ⟨0, h⟩) else .inr (.inl 4)))
    | .inr (.inl 4) => .load (fun _ ↦ s₀) .halt
    | .inr (.inr i) => .pop (.inl (eK.symm i)) (fun s o ↦ (s.1, s.2.1, o.isSome))
        (.branch (fun s ↦ s.2.2) (.goto fun _ ↦ .inr (.inr i)) (.goto fun _ ↦
          if h : i.1 + 1 < nK then .inr (.inr ⟨i.1 + 1, h⟩) else .inr (.inl 4)))
  let tm' : FinTM2 :=
    { K := M.tm.K ⊕ Fin 4, k₀ := .inr 0, k₁ := .inr 3, Γ := ClockΓ M.tm αΓ,
      Λ := ClockΛ M.tm.Λ nK, main := .inr (.inl 0), σ := Clockσ M.tm.σ αΓ,
      initialState := s₀, Γk₀Fin := (inferInstance : Fintype (αΓ ⊕ Unit)), m := cProg }
  let uR := update_mkClockStk_inr (tm := M.tm) (αΓ := αΓ)
  have hsplit : ∀ (as : List αΓ) (B : ℕ) L₁ L₂ s, ∃ s', (flip bind tm'.step)^[as.length + B + 1]
      (some ⟨some (.inr (.inl 0)), s, stk eS (as.map Sum.inl ++ (List.replicate B ()).map Sum.inr)
        L₁ L₂ []⟩) = some ⟨some (.inr (.inl 1)), s', stk eS []
          ((as.map M.inputAlphabet.invFun).reverse ++ L₁) (List.replicate B () ++ L₂) []⟩ := by
    intro as; induction as with
    | nil => intro B; induction B with
      | zero => exact fun _ _ _ ↦ ⟨_, evals_one (by
          dsimp only [tm', FinTM2.step, TM2.step, cProg, TM2.stepAux, stk, mkClockStk]
          simp only [List.map_nil, List.replicate_zero, List.nil_append, List.head?_nil,
            Option.isSome_none, Bool.cond_false, List.tail_nil, List.reverse_nil]
          rw [(uR _ _ _ _ _).1]; rfl)⟩
      | succ B ih =>
        intro L₁ L₂ s; obtain ⟨s', hs'⟩ := ih L₁ (() :: L₂) (s.1, some (.inr ()), false)
        exact ⟨s', evals_step_add (b := ⟨some (.inr (.inl 0)), (s.1, some (.inr ()), false),
          stk eS ([].map Sum.inl ++ (List.replicate B ()).map Sum.inr) L₁ (() :: L₂) []⟩)
          (by dsimp only [tm', FinTM2.step, TM2.step, cProg, TM2.stepAux, stk, mkClockStk]
              rw [(uR _ _ _ _ _).1]; simp [List.replicate_succ, mkClockStk, (uR _ _ _ _ _).2.2.1]
              rfl)
          (by rw [List.replicate_succ', List.append_assoc, List.singleton_append]; exact hs')⟩
    | cons a as ih =>
      intro B L₁ L₂ s
      obtain ⟨s', hs'⟩ := ih B (M.inputAlphabet.invFun a :: L₁) L₂ (s.1, some (.inl a), false)
      rw [List.length_cons, show as.length + 1 + B + 1 = (as.length + B + 1) + 1 by omega]
      exact ⟨s', evals_step_add (b := ⟨some (.inr (.inl 0)), (s.1, some (.inl a), false),
        stk eS (as.map Sum.inl ++ (List.replicate B ()).map Sum.inr)
          (M.inputAlphabet.invFun a :: L₁) L₂ []⟩)
        (by dsimp only [tm', FinTM2.step, TM2.step, cProg, TM2.stepAux, stk, mkClockStk, decIn]
            rw [(uR _ _ _ _ _).1]; simp [mkClockStk, (uR _ _ _ _ _).2.1]; rfl)
        (by simpa [List.reverse_cons, List.append_assoc] using hs')⟩
  have hrev : ∀ L₁ S L₂ s, (flip bind tm'.step)^[L₁.length + 1]
      (some ⟨some (.inr (.inl 1)), s, stk S [] L₁ L₂ []⟩) = some ⟨some (.inl M.tm.main), s₀,
        stk (update S M.tm.k₀ (L₁.reverse ++ S M.tm.k₀)) [] [] L₂ []⟩ := by
    intro L₁; induction L₁ with
    | nil => exact fun _ _ _ ↦ evals_one (by
        dsimp only [tm', FinTM2.step, TM2.step, cProg, TM2.stepAux, stk, mkClockStk]
        simp only [List.head?_nil, Option.map_none, Option.isSome_none, Bool.cond_false,
          List.tail_nil, List.reverse_nil, List.nil_append]
        rw [(uR _ _ _ _ _).2.1]; simp [update_eq_self]; rfl)
    | cons a as ih =>
      intro S L₂ s; rw [List.length_cons, show as.length + 1 + 1 = (as.length + 1) + 1 by omega]
      let sa : Clockσ M.tm.σ αΓ := (s.1, some (.inl (M.inputAlphabet.toFun a)), false)
      exact evals_step_add (b := ⟨some (.inr (.inl 1)), sa,
        stk (update S M.tm.k₀ (a :: S M.tm.k₀)) [] as L₂ []⟩)
        (by dsimp only [tm', FinTM2.step, TM2.step, cProg, TM2.stepAux, stk, mkClockStk, decIn, sa]
            rw [(uR _ _ _ _ _).2.1]; simp [mkClockStk, update_mkClockStk_inl]; rfl)
        (by simpa [List.reverse_cons, List.append_assoc] using
          ih (update S M.tm.k₀ (a :: S M.tm.k₀)) L₂ sa)
  have hclearTail : ∀ r ≤ nK, ∀ S, (∀ j : Fin nK, j.1 < nK - r → S (eK.symm j) = []) →
      ∀ Blen, (∀ k, (S k).length ≤ Blen) → ∀ L₃ s, ∃ m s', m ≤ r * (Blen + 1) ∧
        (flip bind tm'.step)^[m] (some ⟨some (if h : nK - r < nK then .inr (.inr ⟨nK - r, h⟩)
          else .inr (.inl 4)), s, stk S [] [] [] L₃⟩) =
        some ⟨some (.inr (.inl 4)), s', stk eS [] [] [] L₃⟩ := by
    intro r; induction r with
    | zero =>
      intro _ S hz _ _ L₃ s; have hS0 : S = eS := funext fun k ↦ by
        have := hz (eK k) (by omega); rwa [Equiv.symm_apply_apply] at this
      exact ⟨0, s, Nat.zero_le _, by subst hS0; simp⟩
    | succ r ih =>
      intro hr S hz Blen hbl L₃ s; have hlt : nK - (r + 1) < nK := by omega
      let i : Fin nK := ⟨nK - (r + 1), hlt⟩
      obtain ⟨s1, hs1⟩ := evals_pop_clear (tm := tm') (.inr (.inr i))
        (if h : i.1 + 1 < nK then .inr (.inr ⟨i.1 + 1, h⟩) else .inr (.inl 4)) (.inl (eK.symm i))
        (fun s o ↦ (s.1, s.2.1, o.isSome)) (fun s ↦ s.2.2) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
        (stk S [] [] [] L₃) s
      dsimp only [stk] at hs1; rw [update_mkClockStk_inl] at hs1; dsimp only [mkClockStk] at hs1
      rw [show (if h : i.1 + 1 < nK then (.inr (.inr ⟨i.1 + 1, h⟩) : ClockΛ M.tm.Λ nK) else
          .inr (.inl 4)) = if h : nK - r < nK then .inr (.inr ⟨nK - r, h⟩) else .inr (.inl 4) by
        have : i.1 + 1 = nK - r := by dsimp [i]; omega
        split_ifs <;> first | (congr 2; exact Fin.ext this) | omega | rfl] at hs1
      obtain ⟨m2, s2, hm2, hs2⟩ := ih (by omega) (update S (eK.symm i) []) (fun j hj ↦ by
        by_cases hji : j = i; · subst hji; simp
        · rw [update_of_ne (eK.symm.injective.ne hji)]
          exact hz j (by have : j.1 ≠ i.1 := fun h ↦ hji (Fin.ext h); dsimp [i] at *; omega)) Blen
        (fun k ↦ by by_cases hk : k = eK.symm i; · subst hk; simp
                    · rw [update_of_ne hk]; exact hbl k) L₃ s1
      refine ⟨m2 + ((S (eK.symm i)).length + 1), s2, by have := hbl (eK.symm i); nlinarith, ?_⟩
      simp only [hlt, ↓reduceDIte]; rw [iterate_add_apply, hs1]; exact hs2
  let Ptime : Polynomial ℕ :=
    Polynomial.C (nK * (M.tm.stepPushBound + 1) + 4) * Polynomial.X + Polynomial.C (nK + 6)
  refine Computability.computableInPolyTime_iff.mpr
    ⟨⟨{ tm := tm', inputAlphabet := Equiv.refl _, outputAlphabet := Equiv.refl _ }, Ptime,
      fun ⟨x, B⟩ ↦ ?_⟩⟩
  have hex : ∃ m, (flip bind tm'.step)^[m] (some (initList tm' (List.map (Equiv.refl _).invFun
      (encodeProdList ea unaryUnit (x, B))))) = Option.map (haltList tm')
      (some (List.map (Equiv.refl _).invFun (if (M.outputsFun x).steps ≤ B then encodeBool (d x)
        else []))) ∧ m ≤ Ptime.eval (encodeProdList ea unaryUnit (x, B)).length := by
    set Lx := (ea x).map M.inputAlphabet.invFun; let hout := M.outputsFun x
    have hinit_eq : initList tm' (List.map (Equiv.refl _).invFun (encodeProdList ea unaryUnit
        (x, B))) = ⟨some (.inr (.inl 0)), s₀,
          stk eS ((ea x).map Sum.inl ++ (List.replicate B ()).map Sum.inr) [] [] []⟩ := by
      simp only [initList, tm', encodeProdList_apply, unaryUnit_def]; congr 1; funext k
      rcases k with k | k <;> [simp [stk, mkClockStk, eS]; (fin_cases k <;> simp [stk, mkClockStk])]
    have hhalt_eq : ∀ out : List Bool, haltList tm' (List.map (Equiv.refl _).invFun out) =
        ⟨none, s₀, stk eS [] [] [] out⟩ := fun out ↦ by
      simp only [haltList, tm']; congr 1; funext k
      rcases k with k | k <;> [simp [stk, mkClockStk, eS]; (fin_cases k <;> simp [stk, mkClockStk])]
    obtain ⟨s1, hs1⟩ := hsplit (ea x) B [] [] s₀
    have hs2 := hrev Lx.reverse eS (List.replicate B ()) s1
    simp only [List.append_nil, List.reverse_reverse, List.length_reverse, eS] at hs1 hs2
    have hS0 : update eS M.tm.k₀ Lx = (initList M.tm Lx).stk := funext fun k ↦ by
      simp only [initList]; by_cases hk : k = M.tm.k₀ <;> [(subst hk; simp); simp [hk, eS]]
    rw [hS0] at hs2
    have hlen_bound : ∀ {j} {c : M.tm.Cfg}, (flip bind M.tm.step)^[j] (some (initList M.tm Lx)) =
        some c → ∀ k, (c.stk k).length ≤ (ea x).length + j * M.tm.stepPushBound := fun hMc k ↦ by
      have := M.tm.length_iterate_step_stk_le _ hMc k
      have : ((initList M.tm Lx).stk k).length ≤ (ea x).length := by
        simp only [initList]; split_ifs with hk <;> [(subst hk; simp [Lx]); simp]
      omega
    have hsim_trace : ∀ j ≤ min hout.steps B, ∃ (c : M.tm.Cfg) (s' : Clockσ M.tm.σ αΓ),
        (flip bind M.tm.step)^[j] (some (initList M.tm Lx)) = some c ∧
        (j < hout.steps → c.l.isSome) ∧ (flip bind tm'.step)^[j] (some ⟨some (.inl M.tm.main),
          s₀, stk (initList M.tm Lx).stk [] [] (List.replicate B ()) []⟩) = some
          ⟨some (c.l.elim (.inr (.inl 2)) .inl), s',
            stk c.stk [] [] (List.replicate (B - j) ()) []⟩ ∧ s'.1 = c.var := by
      intro j; induction j with
      | zero => exact fun _ ↦ ⟨initList M.tm Lx, s₀, rfl,
          fun _ ↦ by simp [initList], by simp [initList], rfl⟩
      | succ j ih =>
        intro hj; obtain ⟨c, s', hMc, hsome_c, htm_c, hs1_c⟩ := ih (by omega)
        rcases hcl : c.l with _ | l
        · exact absurd hcl (by have := hsome_c (by omega); simp [hcl] at this)
        let c' : M.tm.Cfg := TM2.stepAux (M.tm.m l) c.var c.stk
        have hMc' : (flip bind M.tm.step)^[j + 1] (some (initList M.tm Lx)) = some c' := by
          rw [iterate_succ_apply', hMc]; cases c; dsimp at hcl; subst hcl; rfl
        refine ⟨c', (c'.var, s'.2.1, true), hMc', fun hj' ↦ ?_, ?_, rfl⟩
        · have hst := step_some_of_evals_lt hj' hMc' hout.evals_in_steps
          cases hl' : c'.l with | some _ => rfl | none =>
            rcases c' with ⟨l', v', S'⟩; simp only at hl'; subst hl'; cases hst
        · rw [iterate_succ_apply', htm_c, show B - j = (B - (j + 1)) + 1 by omega,
            List.replicate_succ]; simp only [hcl, Option.elim_some]
          dsimp only [flip, Bind.bind, Option.bind, tm', FinTM2.step, TM2.step, cProg,
            TM2.stepAux, stk, mkClockStk]
          rw [(uR _ _ _ _ _).2.2.1]; simp only [List.head?_cons, List.tail_cons,
            Option.isSome_some, Bool.cond_true]
          have hlift := liftClockStmt_stepAux (nK := nK) (M.tm.m l) (s'.1, s'.2.1, true)
            c.stk [] [] (List.replicate (B - (j + 1)) ()) []
          dsimp only [c']; rw [← hs1_c]; exact congrArg some hlift
    set outList : List Bool := if hout.steps ≤ B then encodeBool (d x) else []
    have hreach_clear : ∃ (m3 : ℕ) (S3 : ∀ k, List (M.tm.Γ k)) (Lfuel : List Unit)
        (s3 : Clockσ M.tm.σ αΓ), m3 ≤ B + 1 ∧ Lfuel.length ≤ B ∧
        (∀ k, (S3 k).length ≤ (ea x).length + B * M.tm.stepPushBound) ∧ (flip bind tm'.step)^[m3]
          (some ⟨some (.inl M.tm.main), s₀, stk (initList M.tm Lx).stk [] []
            (List.replicate B ()) []⟩) =
        some ⟨some (.inr (.inl 3)), s3, stk S3 [] [] Lfuel outList⟩ := by
      by_cases hle : hout.steps ≤ B
      · obtain ⟨c, s', hMc, -, htm_c, -⟩ := hsim_trace hout.steps (by omega)
        obtain rfl := Option.some.inj (hMc.symm.trans hout.evals_in_steps)
        refine ⟨hout.steps + 1, _, List.replicate (B - hout.steps) (), (s'.1, s'.2.1, d x),
          by omega, by simp, fun k ↦ (hlen_bound hMc k).trans
            (Nat.add_le_add_left (Nat.mul_le_mul_right _ hle) _), ?_⟩
        rw [iterate_succ_apply', htm_c]; simp only [haltList, Option.elim_none]
        dsimp only [flip, Bind.bind, Option.bind, tm', FinTM2.step, TM2.step, cProg, TM2.stepAux,
          stk, mkClockStk]; rw [(uR _ _ _ _ _).2.2.2]
        simp [haltList, encodeBool, outList, hle]; rfl
      · obtain ⟨c, s', hMc, hsome_c, htm_c, -⟩ := hsim_trace B (by omega)
        rcases hcl : c.l with _ | l
        · exact absurd hcl (by have := hsome_c (by omega); simp [hcl] at this)
        refine ⟨B + 1, c.stk, [], (s'.1, s'.2.1, false), le_rfl, by simp, hlen_bound hMc, ?_⟩
        rw [iterate_succ_apply', htm_c]; simp only [hcl, Option.elim_some, Nat.sub_self,
          List.replicate_zero]; dsimp only [flip, Bind.bind, Option.bind, tm', FinTM2.step,
          TM2.step, cProg, TM2.stepAux, stk, mkClockStk]
        rw [(uR _ _ _ _ _).2.2.1]; simp [outList, hle]; rfl
    obtain ⟨m3, S3, Lfuel, s3, hm3, hLf, hS3, htm3⟩ := hreach_clear
    obtain ⟨s4, hs4⟩ := evals_pop_clear (tm := tm') (.inr (.inl 3))
      (if h : 0 < nK then .inr (.inr ⟨0, h⟩) else .inr (.inl 4)) (.inr 2)
      (fun s o ↦ (s.1, s.2.1, o.isSome)) (fun s ↦ s.2.2) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
      (stk S3 [] [] Lfuel outList) s3
    dsimp only [stk] at hs4; rw [(uR _ _ _ _ _).2.2.1] at hs4; dsimp only [mkClockStk] at hs4
    obtain ⟨m5, s5, hm5, hs5⟩ := hclearTail nK le_rfl S3 (fun _ _ ↦ by omega)
      ((ea x).length + B * M.tm.stepPushBound) hS3 outList s4
    rw [Nat.sub_self] at hs5; rw [List.length_map] at hs2
    refine ⟨1 + m5 + (Lfuel.length + 1) + m3 + ((ea x).length + 1) + ((ea x).length + B + 1),
      ?_, ?_⟩
    · rw [hinit_eq, Option.map_some, hhalt_eq, iterate_add_apply, hs1, iterate_add_apply, hs2,
        iterate_add_apply, htm3, iterate_add_apply, hs4, iterate_add_apply, hs5]
      exact evals_one rfl
    · simp only [Ptime, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, length_encodeProdList, length_unaryUnit]
      have : (ea x).length + B * M.tm.stepPushBound ≤
          (M.tm.stepPushBound + 1) * ((ea x).length + B) := (by nlinarith); nlinarith
  exact ⟨⟨Classical.choose hex, (Classical.choose_spec hex).1⟩, (Classical.choose_spec hex).2⟩
end KernelEquivHelpers

open Computability Turing in
/-- Forward direction: every language in `InFPT` is `IsTM2Decidable` and admits a kernel. -/
theorem inFPT_imp_isTM2Decidable_and_hasComputableKernel {α αΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {κ : α → ℕ} {L : Set α} (hFPT : Computability.InFPT ea κ L) :
    IsTM2Decidable ea L ∧ HasComputableKernel ea κ L := by
  classical
  rcases Computability.inFPT_iff.mp hFPT with ⟨d, hd, hcomp⟩
  rcases Computability.computableInFPTTime_iff.mp hcomp with ⟨g, c, hg, ⟨M⟩⟩
  let Md : TM2Computable ea encodeBool d :=
    { toTM2ComputableAux := M.toTM2ComputableAux
      outputsFun := fun a ↦ (M.outputsFun a).toTM2Outputs }
  refine ⟨⟨d, hd, ⟨Md⟩⟩, ?_⟩
  by_cases hEmpty : IsEmpty α
  · exact ⟨id, fun _ ↦ 0, computableInPolyTime_id ea, Computable.const 0,
      fun x ↦ hEmpty.elim x, fun x ↦ hEmpty.elim x⟩
  have hNonempty : Nonempty α := not_isEmpty_iff.mp hEmpty
  by_cases hTriv : (∀ x, x ∈ L) ∨ (∀ x, x ∉ L)
  · let x₀ := Classical.arbitrary α
    exact ⟨fun _ ↦ x₀, fun _ ↦ max (ea x₀).length (κ x₀), computableInPolyTime_const ea ea x₀,
      Computable.const _, fun x ↦ by rcases hTriv with h | h <;> simp [h x, h x₀],
      fun _ ↦ ⟨le_max_left _ _, le_max_right _ _⟩⟩
  push Not at hTriv; rcases hTriv with ⟨⟨xNo, hxNo⟩, ⟨xYes, hxYes⟩⟩
  have hΓne : Nonempty (Md.tm.Γ Md.tm.k₀) := by
    by_contra hE; have heq := (tm2_empty_tape_eq Md (not_nonempty_iff.mp hE) xYes xNo).2
    rw [(hd xYes).mp hxYes] at heq; exact hxNo ((hd xNo).mpr heq.symm)
  let qB : Polynomial ℕ := (Polynomial.X + 1) ^ (c + 1)
  let runC : α → List Bool :=
    fun x ↦ if (Md.outputsFun x).steps ≤ qB.eval (ea x).length then encodeBool (d x) else []
  have hclock : ComputableInPolyTime ea (id : List Bool → List Bool) runC :=
    ((computableInPolyTime_id ea).prodMk (computableInPolyTime_evalPoly_unary ea qB)).comp
      (tm2_clocked_run Md (Classical.choice hΓne))
  let K : α → α := fun x ↦
    if !decide ((runC x).length = 0) then (if (runC x).headD false then xYes else xNo) else x
  let C₀ := max (max (ea xYes).length (ea xNo).length) (max (κ xYes) (κ xNo))
  let h : ℕ → ℕ := fun k ↦ max (max (g k) k) C₀
  refine ⟨K, h, ComputableInPolyTime.ite (((hclock.comp (computableInPolyTime_length id)).prodMk
      (computableInPolyTime_const ea unaryUnit 0)).comp computableInPolyTime_eq_unary).not
    (ComputableInPolyTime.ite (hclock.comp computableInPolyTime_list_headD)
      (computableInPolyTime_const ea ea xYes) (computableInPolyTime_const ea ea xNo))
    (computableInPolyTime_id ea), (Primrec₂.to_comp Primrec.nat_max).comp
    ((Primrec₂.to_comp Primrec.nat_max).comp hg Computable.id) (Computable.const C₀),
    fun x ↦ ?_, fun x ↦ ?_⟩
  · by_cases hle : (Md.outputsFun x).steps ≤ qB.eval (ea x).length
    · cases hdx : d x <;> simp [K, runC, hle, encodeBool, hd x, hdx, hxYes, hxNo]
    · simp [K, runC, hle]
  · by_cases hle : (Md.outputsFun x).steps ≤ qB.eval (ea x).length
    · cases hdx : d x <;> simp [K, runC, hle, encodeBool, hdx, h, C₀]
    · simp only [K, runC, hle, ↓reduceIte, List.length_nil, decide_true, Bool.not_true,
        Bool.false_eq_true]
      have hst' := (M.outputsFun x).steps_le_m
      have hqb : qB.eval (ea x).length = ((ea x).length + 1) * ((ea x).length + 1) ^ c := by
        simp [qB, pow_succ']
      have hlen_lt : (ea x).length + 1 < g (κ x) := by
        by_contra hge; push Not at hge
        exact absurd (hst'.trans (Nat.mul_le_mul_right (((ea x).length + 1) ^ c) hge))
          (not_le.mpr (hqb ▸ Nat.lt_of_not_ge hle))
      exact ⟨le_trans (by omega) (le_trans (le_max_left _ _) (le_max_left _ _)),
        le_trans (le_max_right _ _) (le_max_left _ _)⟩

open Computability Turing in
/-- Backward direction: `IsTM2Decidable` and `HasComputableKernel` imply `InFPT`. -/
theorem isTM2Decidable_and_hasComputableKernel_imp_inFPT {α αΓ : Type}
    [Primcodable α] [Primcodable αΓ] [Finite αΓ] {ea : α → List αΓ} {κ : α → ℕ} {L : Set α}
    (hea : Computable ea) (dec : List αΓ → Option α) (hdec : Computable dec)
    (hinv : ∀ x, dec (ea x) = some x) (hDec : IsTM2Decidable ea L)
    (hKer : HasComputableKernel ea κ L) : Computability.InFPT ea κ L := by
  classical
  let _ := Fintype.ofFinite αΓ; rcases hDec with ⟨d, hd, ⟨Md⟩⟩
  rcases hKer with ⟨K, h, hKpoly, hh, hKmem, hKsize⟩
  rcases Computability.computableInPolyTime_iff.mp hKpoly with ⟨MK⟩
  by_cases hEmpty : IsEmpty α
  · exact Computability.inFPT_iff.mpr ⟨fun _ ↦ false, fun x ↦ hEmpty.elim x,
      (computableInPolyTime_const ea encodeBool false).computableInFPTTime⟩
  have hbound : ∃ (maxTime : ℕ → ℕ), Computable maxTime ∧
      ∀ (y : α) (m : ℕ), (ea y).length ≤ m → (Md.outputsFun y).steps ≤ maxTime m := by
    by_cases hΓ : IsEmpty (Md.tm.Γ Md.tm.k₀)
    · let y₀ := Classical.choice (not_isEmpty_iff.mp hEmpty)
      exact ⟨fun _ ↦ (Md.outputsFun y₀).steps, Computable.const _,
        fun y _ _ ↦ (tm2_empty_tape_eq Md hΓ y y₀).1.le⟩
    · obtain ⟨Mclk⟩ := Computability.computableInPolyTime_iff.mp
        (tm2_clocked_run Md (Classical.choice (not_isEmpty_iff.mp hΓ)))
      have hrep : Primrec (fun n : ℕ ↦ List.replicate n (Sum.inr () : αΓ ⊕ Unit)) :=
        ((Primrec.nat_rec (α := ℕ) (Primrec.const []) (Primrec.list_cons.comp
          (Primrec.const (.inr ())) (Primrec.snd.comp Primrec.snd)).to₂).comp
          Primrec.id Primrec.id).of_eq fun n ↦ by
            induction n with | zero => rfl | succ _ ih => exact congrArg (Sum.inr () :: ·) ih
      have hprod_comp : Computable (encodeProdList ea unaryUnit) :=
        (Computable.list_append.comp ((Primrec.list_map Primrec.id
          (Primrec.sumInl.comp Primrec.snd).to₂).to_comp.comp (hea.comp Computable.fst))
          (hrep.to_comp.comp Computable.snd)).of_eq fun ⟨x, n⟩ ↦ by
            simp [encodeProdList_apply, unaryUnit_def, List.map_replicate]
      let haltedAt : α × ℕ → Bool := fun p ↦ decide ((Md.outputsFun p.1).steps ≤ p.2)
      have hhalted_comp : Computable haltedAt := ((Primrec.ite (Primrec.eq.comp Primrec.list_length
        (Primrec.const 0)) (Primrec.const false) (Primrec.const true)).to_comp.comp
        (Mclk.toTM2ComputableInTime.toTM2Computable.computable_of_encoding hprod_comp Computable.id
          fun _ ↦ rfl)).of_eq fun ⟨y, t⟩ ↦ by
            by_cases hle : (Md.outputsFun y).steps ≤ t <;> simp [haltedAt, hle, encodeBool]
      let testHalt : List αΓ → ℕ → Bool := fun w t ↦
        match dec w with | some y => if ea y = w then haltedAt (y, t) else true | none => true
      have htest_comp : Computable₂ testHalt :=
        (Computable.option_casesOn (hdec.comp Computable.fst) (Computable.const true)
          (Computable.cond ((Primrec.ite Primrec.eq (Primrec.const true)
            (Primrec.const false)).to_comp.comp ((hea.comp Computable.snd).pair
              (Computable.fst.comp Computable.fst))) (hhalted_comp.comp (Computable.snd.pair
                (Computable.snd.comp Computable.fst))) (Computable.const true)).to₂).of_eq
          fun ⟨w, t⟩ ↦ by
            cases hdw : dec w with
            | none => simp [testHalt, hdw]
            | some y => by_cases heq : ea y = w <;> simp [testHalt, hdw, heq]
      have htotal : ∀ w : List αΓ, ∃ t : ℕ, testHalt w t = true := fun w ↦ by
        cases hdw : dec w with
        | none => exact ⟨0, by simp [testHalt, hdw]⟩
        | some y => by_cases heq : ea y = w <;>
            [exact ⟨(Md.outputsFun y).steps, by simp [testHalt, hdw, heq, haltedAt]⟩;
             exact ⟨0, by simp [testHalt, hdw, heq]⟩]
      let haltTime : List αΓ → ℕ := fun w ↦ Nat.find (htotal w)
      have hhalt_comp : Computable haltTime := Partrec.of_eq (Partrec.rfind
          (p := fun w t ↦ Part.some (testHalt w t)) htest_comp.partrec) fun w ↦ Part.eq_some_iff.mpr
        ((@Nat.mem_rfind (fun t ↦ Part.some (testHalt w t)) (haltTime w)).mpr
          ⟨Part.mem_some_iff.mpr (Nat.find_spec (htotal w)).symm, fun hm ↦
            Part.mem_some_iff.mpr (Bool.eq_false_iff.mpr (Nat.find_min (htotal w) hm)).symm⟩)
      let elems : List αΓ := (Finset.univ : Finset αΓ).toList
      let stepW : List (List αΓ) → List (List αΓ) :=
        fun p ↦ p ++ elems.flatMap fun a ↦ p.map (a :: ·)
      have hstepW : Primrec stepW := Primrec.list_append.comp Primrec.id (by
        suffices ∀ es : List αΓ, Primrec (fun p : List (List αΓ) ↦
            es.flatMap fun a ↦ p.map (a :: ·)) from this elems
        intro es; induction es with | nil => exact Primrec.const [] | cons a _ ih =>
          exact Primrec.list_append.comp
            (Primrec.list_map Primrec.id (Primrec.list_cons.comp (Primrec.const a) Primrec.snd)) ih)
      let allW : ℕ → List (List αΓ) := fun m ↦ Nat.rec [[]] (fun _ p ↦ stepW p) m
      have hallW : Primrec allW := (Primrec.nat_rec (α := ℕ) (Primrec.const [[]])
        (hstepW.comp (Primrec.snd.comp Primrec.snd)).to₂).comp Primrec.id Primrec.id
      have hmem : ∀ m (w : List αΓ), w.length ≤ m → w ∈ allW m := fun m ↦ by
        induction m with
        | zero =>
          exact fun w hw ↦ by simp [allW, List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hw)]
        | succ m ih =>
          rintro (_ | ⟨a, ws⟩) hw
          · exact List.mem_append_left _ (ih [] (Nat.zero_le m))
          · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨a, Finset.mem_toList.mpr
              (Finset.mem_univ a), List.mem_map.mpr ⟨ws, ih ws (by simp at hw; omega), rfl⟩⟩)
      let maxOver : List (List αΓ) → ℕ :=
        fun ws ↦ Nat.rec 0 (fun j acc ↦ max acc (Option.casesOn (ws[j]?) 0 haltTime)) ws.length
      have hmaxC : Computable maxOver := (Computable.nat_rec Computable.list_length
        (Computable.const 0) (((Primrec₂.to_comp Primrec.nat_max).comp
          (Computable.snd.comp Computable.snd) (Computable.option_casesOn
            (Computable.list_getElem?.comp Computable.fst (Computable.fst.comp Computable.snd))
            (Computable.const 0) (hhalt_comp.comp Computable.snd).to₂)).to₂)).of_eq fun _ ↦ rfl
      have hmaxGe : ∀ ws w, w ∈ ws → haltTime w ≤ maxOver ws := fun ws w hw ↦ by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
        suffices ∀ n, j < n → haltTime ws[j] ≤ Nat.rec 0
            (fun i acc ↦ max acc (Option.casesOn (ws[i]?) 0 haltTime)) n from this _ hj
        intro n; induction n with
        | zero => omega
        | succ n ih =>
          intro hjn; by_cases hje : j = n
          · subst hje; simp only [List.getElem?_eq_getElem hj]; exact le_max_right _ _
          · exact (ih (by omega)).trans (le_max_left _ _)
      refine ⟨fun m ↦ maxOver (allW m), hmaxC.comp hallW.to_comp, fun y m hm ↦ (by
        simp [haltTime, testHalt, hinv y, haltedAt] :
          (Md.outputsFun y).steps ≤ haltTime (ea y)).trans (hmaxGe _ _ (hmem m _ hm))⟩
  obtain ⟨maxTime, hmax_comp, hsteps_le⟩ := hbound
  let MdP : TM2ComputableInParamTime ea encodeBool (fun y ↦ (Md.outputsFun y).steps) d :=
    { toTM2ComputableAux := Md.toTM2ComputableAux, outputsFun := fun y ↦ ⟨Md.outputsFun y, le_rfl⟩ }
  let Mcomp := (TM2ComputableInParamTime.of_polyTime MK).comp MdP
  refine Computability.inFPT_iff.mpr ⟨d ∘ K, fun x ↦ (hKmem x).trans (hd (K x)),
    Computability.computableInFPTTime_iff_exists_poly.mpr ⟨fun k ↦ 3 + 2 * h k + maxTime (h k),
      MK.time + 1, (Primrec₂.to_comp Primrec.nat_add).comp ((Primrec₂.to_comp Primrec.nat_add).comp
        (Computable.const 3) ((Primrec₂.to_comp Primrec.nat_mul).comp (Computable.const 2) hh))
        (hmax_comp.comp hh), ⟨Mcomp.mono fun x ↦ by
          have hlen := (hKsize x).1; have hmt := hsteps_le (K x) _ hlen
          simp only [Polynomial.eval_add, Polynomial.eval_one]; nlinarith⟩⟩⟩

/-- Kernelization characterization of `FPT`: relative to a computable codec `(ea, dec)` over a
finite tape alphabet, `InFPT ea κ L ↔ IsTM2Decidable ea L ∧ HasComputableKernel ea κ L`. -/
theorem isFPT_iff_decidableWithComputableKernel {α αΓ : Type}
    [Primcodable α] [Primcodable αΓ] [Finite αΓ] {ea : α → List αΓ} {κ : α → ℕ} {L : Set α}
    (hea : Computable ea) (dec : List αΓ → Option α) (hdec : Computable dec)
    (hinv : ∀ x, dec (ea x) = some x) :
    Computability.InFPT ea κ L ↔ IsTM2Decidable ea L ∧ HasComputableKernel ea κ L :=
  ⟨inFPT_imp_isTM2Decidable_and_hasComputableKernel,
   fun ⟨hDec, hKer⟩ ↦ isTM2Decidable_and_hasComputableKernel_imp_inFPT hea dec hdec hinv hDec hKer⟩

/-- Bundled Vertex Cover kernelization theorem combining Buss's `k^2 + k` vertex and `k^2` edge
kernel with Nemhauser–Trotter's `2k` half-integral LP kernel and persistence. -/
theorem vertexCover_bussKernel_nemhauserTrotter2k {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    let H := MyhillKernelLamport.bussHighDegreeSet G k
    let R := MyhillKernelLamport.bussReducedVerts G k
    ((∃ S : Finset V, G.IsVertexCover (S : Set V) ∧ S.card ≤ k) ↔
      H.card ≤ k ∧ ∃ S' : Finset R,
        (G.induce (R : Set V)).IsVertexCover (S' : Set _) ∧ S'.card ≤ k - H.card) ∧
    ((∃ S : Finset V, G.IsVertexCover (S : Set V) ∧ S.card ≤ k) →
      H.card ≤ k ∧ (G.induce (R : Set V)).edgeFinset.card ≤ (k - H.card) * k ∧
        (G.induce (R : Set V)).edgeFinset.card ≤ k ^ 2 ∧
        R.card ≤ (k - H.card) * (k + 1) ∧ R.card ≤ k ^ 2 + k) ∧
    (∃ x : V → ℚ, MyhillKernelLamport.IsFractionalVertexCover G x ∧
      (∀ v, x v = 0 ∨ x v = 1 / 2 ∨ x v = 1) ∧
      (∀ y : V → ℚ, MyhillKernelLamport.IsFractionalVertexCover G y → ∑ v, x v ≤ ∑ v, y v) ∧
      let V₀ := Finset.univ.filter fun v ↦ x v = 0
      let V₁ := Finset.univ.filter fun v ↦ x v = 1
      let Vₕ := Finset.univ.filter fun v ↦ x v = 1 / 2
      (∀ S : Finset V, G.IsVertexCover (S : Set V) →
        G.IsVertexCover (((S \ V₀) ∪ V₁ : Finset V) : Set V) ∧ ((S \ V₀) ∪ V₁).card ≤ S.card) ∧
      ((∃ S : Finset V, G.IsVertexCover (S : Set V) ∧ S.card ≤ k) ↔
        V₁.card ≤ k ∧ ∃ S' : Finset Vₕ,
          (G.induce (Vₕ : Set V)).IsVertexCover (S' : Set Vₕ) ∧ S'.card ≤ k - V₁.card) ∧
      ((∃ S : Finset V, G.IsVertexCover (S : Set V) ∧ S.card ≤ k) →
        V₁.card ≤ k ∧ Vₕ.card ≤ 2 * (k - V₁.card) ∧ Vₕ.card ≤ 2 * k)) := by
  refine ⟨MyhillKernelLamport.buss_vertexCover_reduction G k,
    MyhillKernelLamport.buss_vertexCover_kernel G k, ?_⟩
  obtain ⟨x, hcov, hhalf, hopt, heqv, h2k⟩ :=
    MyhillKernelLamport.nemhauserTrotter_halfIntegral_vertexCoverKernel G k
  exact ⟨x, hcov, hhalf, hopt,
    (MyhillKernelLamport.nemhauserTrotter_persistence G x hcov hhalf hopt).1, heqv, h2k⟩

end Computability

/-! ## Section 2: Finite Bipartite König–Egerváry and Crown Lemma -/

namespace SimpleGraph

section BipartiteCrown
open Finset

/-- Finite bipartite König–Egerváry theorem via capacitated matching duality. -/
theorem exists_bipartite_konigEgervary {L R : Type*} [Finite L] [Finite R] (E : L → R → Prop) :
    ∃ (A : Finset L) (B : Finset R) (S : Finset L) (f : S → R),
      (∀ u v, E u v → u ∈ A ∨ v ∈ B) ∧ Function.Injective f ∧
      (∀ u : S, E u.1 (f u)) ∧ S.card = A.card + B.card := by
  classical
  let _ := Fintype.ofFinite L; let _ := Fintype.ofFinite R
  let G : SimpleGraph (L ⊕ R) :=
    { Adj := fun x y ↦ match x, y with
        | .inl u, .inr v => E u v
        | .inr v, .inl u => E u v
        | _, _ => False
      symm := ⟨fun x y h ↦ by cases x <;> cases y <;> exact h⟩
      loopless := ⟨fun x h ↦ by cases x <;> exact h⟩ }
  let Γ := Graph.ofSimpleGraph G
  have : Fintype Γ.vertexSet := Fintype.ofFinite _; have : Fintype Γ.edgeSet := Fintype.ofFinite _
  let L₀ : Finset Γ.vertexSet := univ.filter fun v ↦ v.1 ∈ Set.range Sum.inl
  let R₀ : Finset Γ.vertexSet := univ.filter fun v ↦ v.1 ∈ Set.range Sum.inr
  have hLR : Γ.IsBipartition L₀ R₀ := by
    rw [isBipartition_ofSimpleGraph_iff,
      show Subtype.val '' (L₀ : Set Γ.vertexSet) = Set.range Sum.inl by ext x; simp [L₀, Γ],
      show Subtype.val '' (R₀ : Set Γ.vertexSet) = Set.range Sum.inr by ext x; simp [R₀, Γ]]
    refine ⟨⟨Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ Sum.inl_ne_inr (h1.trans h2.symm),
      fun {x y} hxy ↦ by cases x <;> cases y <;> simp [G] at hxy
                         · exact Or.inl ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
                         · exact Or.inr ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩⟩,
      by ext x; cases x <;> simp⟩
  obtain ⟨x, C, hx, hC, hsum⟩ := hLR.exists_isCapacitatedMatching_isVertexCover_sum_eq (fun _ ↦ 1)
  have hloopless : Γ.Loopless := hLR.loopless; have hxM := hx.isMatching
  have hC_vc : G.IsVertexCover (Subtype.val '' (C : Set Γ.vertexSet)) :=
    (isVertexCover_ofSimpleGraph_image_iff ..).mpr hC
  let E₀ : Finset Γ.edgeSet := univ.filter fun e ↦ x e ≠ 0
  have hE₀_card : E₀.card = C.card := by
    have := hx.sum_eq_card_support; rw [hsum] at this; simpa [E₀] using this.symm
  let A : Finset L := univ.filter fun u ↦ (.inl u : L ⊕ R) ∈ Subtype.val '' (C : Set Γ.vertexSet)
  let B : Finset R := univ.filter fun v ↦ (.inr v : L ⊕ R) ∈ Subtype.val '' (C : Set Γ.vertexSet)
  let S : Finset L := univ.filter fun u ↦ ∃ e ∈ E₀, (.inl u : L ⊕ R) ∈ (e : Sym2 (L ⊕ R))
  have hlink : ∀ {e : Γ.edgeSet} {x y : L ⊕ R}, (e : Sym2 (L ⊕ R)) = s(x, y) → Γ.IsLink e x y :=
    fun {e _ _} h ↦ (Graph.ofSimpleGraph_isLink ..).mpr ⟨h, by simpa [Γ] using e.2⟩
  have hpair : ∀ u : S, ∃ v : R, ∃ e ∈ E₀, (e : Sym2 (L ⊕ R)) = s(.inl u.1, .inr v) := fun u ↦ by
    obtain ⟨e, he, hu⟩ := (mem_filter.mp u.2).2
    have hGe : G.Adj (.inl u.1) (Sym2.Mem.other hu) := by
      have heG : (e : Sym2 (L ⊕ R)) ∈ G.edgeSet := by simpa [Γ] using e.2
      rwa [← Sym2.other_spec hu] at heG
    cases hy : Sym2.Mem.other hu with
    | inl _ => rw [hy] at hGe; exact False.elim hGe
    | inr v => exact ⟨v, e, he, by rw [← hy, Sym2.other_spec hu]⟩
  let f : S → R := fun u ↦ (hpair u).choose
  have hf_spec : ∀ u : S, ∃ e ∈ E₀, (e : Sym2 (L ⊕ R)) = s(.inl u.1, .inr (f u)) :=
    fun u ↦ (hpair u).choose_spec
  have hS_eq : S.card = E₀.card := card_bij
    (fun u hu ↦ (hf_spec ⟨u, hu⟩).choose)
    (fun u hu ↦ (hf_spec ⟨u, hu⟩).choose_spec.1)
    (fun u₁ hu₁ u₂ hu₂ heq ↦ by
      have h1 := (hf_spec ⟨u₁, hu₁⟩).choose_spec.2
      have h2 := (hf_spec ⟨u₂, hu₂⟩).choose_spec.2
      rw [heq] at h1
      rcases Sym2.eq_iff.mp (h1.symm.trans h2) with ⟨h, _⟩ | ⟨h, _⟩
      · exact Sum.inl.inj h
      · exact False.elim (Sum.inl_ne_inr h))
    (fun e he ↦ by
      rcases e with ⟨e', he'⟩; induction e' using Sym2.ind with | _ a b =>
      cases a <;> cases b <;> try exact False.elim he'
      · rename_i u v
        have hu : u ∈ S := mem_filter.mpr ⟨mem_univ _, ⟨_, he'⟩, he, Sym2.mem_mk_left _ _⟩
        refine ⟨u, hu, hxM.eq_of_inc (mem_filter.mp (hf_spec ⟨u, hu⟩).choose_spec.1).2
          (mem_filter.mp he).2 (hlink (hf_spec ⟨u, hu⟩).choose_spec.2).inc_left
          (hlink rfl).inc_left⟩
      · rename_i v u
        have hu : u ∈ S := mem_filter.mpr ⟨mem_univ _, ⟨_, he'⟩, he, Sym2.mem_mk_right _ _⟩
        refine ⟨u, hu, hxM.eq_of_inc (mem_filter.mp (hf_spec ⟨u, hu⟩).choose_spec.1).2
          (mem_filter.mp he).2 (hlink (hf_spec ⟨u, hu⟩).choose_spec.2).inc_left
          (hlink rfl).inc_right⟩)
  have hC_eq : C.card = A.card + B.card := by
    have hdisj : Disjoint (A.map ⟨Sum.inl, Sum.inl_injective⟩)
        (B.map ⟨Sum.inr, Sum.inr_injective⟩) :=
      Finset.disjoint_left.mpr fun x h1 h2 ↦ by
        rcases mem_map.mp h1 with ⟨_, -, rfl⟩; rcases mem_map.mp h2 with ⟨_, -, h⟩
        exact Sum.inr_ne_inl h
    have hCU : C.image Subtype.val =
        A.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ B.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext x; cases x <;> simp [A, B]
    rw [← card_image_of_injective C Subtype.val_injective, hCU, card_union_of_disjoint hdisj,
      card_map, card_map]
  refine ⟨A, B, S, f, fun u v huv ↦ by
      rcases hC_vc (show G.Adj (.inl u) (.inr v) from huv) with h | h
      · exact Or.inl (mem_filter.mpr ⟨mem_univ _, h⟩)
      · exact Or.inr (mem_filter.mpr ⟨mem_univ _, h⟩),
    fun u₁ u₂ hfeq ↦ by
      obtain ⟨e₁, he₁, hs₁⟩ := hf_spec u₁; obtain ⟨e₂, he₂, hs₂⟩ := hf_spec u₂
      have heq : e₁ = e₂ := hxM.eq_of_inc (mem_filter.mp he₁).2 (mem_filter.mp he₂).2
        (hlink hs₁).inc_right (hfeq ▸ (hlink hs₂).inc_right)
      rw [heq] at hs₁
      rcases Sym2.eq_iff.mp (hs₁.symm.trans hs₂) with ⟨h, _⟩ | ⟨h, _⟩
      · exact Subtype.ext (Sum.inl.inj h)
      · exact False.elim (Sum.inl_ne_inr h),
    fun u ↦ by
      obtain ⟨e, -, hs⟩ := hf_spec u
      have hGe : (e : Sym2 (L ⊕ R)) ∈ G.edgeSet := by simpa [Γ] using e.2
      rw [hs] at hGe; exact hGe, by omega⟩

/-- Crown Lemma via finite bipartite König–Egerváry, producing a
`Computability.MyhillKernelLamport.IsCrownDecomposition`. -/
theorem exists_isCrownDecomposition_of_card_neighbor_lt {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    (hnoiso : ∀ u ∈ I, ∃ v, G.Adj u v)
    (hlt : (I.biUnion fun u ↦ G.neighborFinset u).card < I.card) :
    ∃ C H : Finset V,
      Computability.MyhillKernelLamport.IsCrownDecomposition G (C : Set V) (H : Set V) ∧
      C ⊆ I ∧ H ⊆ (I.biUnion fun u ↦ G.neighborFinset u) := by
  classical
  let N := I.biUnion fun u ↦ G.neighborFinset u; have hltN : N.card < I.card := hlt
  obtain ⟨A, B, S, f, hcov, hfinj, hfadj, hcard⟩ := exists_bipartite_konigEgervary
    (L := {u : V // u ∈ I}) (R := {v : V // v ∈ N}) (fun u v ↦ G.Adj u.1 v.1)
  have hSleN : S.card ≤ N.card :=
    by simpa [card_image_of_injective _ hfinj] using card_le_univ (univ.image f)
  let C := (univ \ A).map (Function.Embedding.subtype _)
  let H := B.map (Function.Embedding.subtype _)
  have hCsub : C ⊆ I := fun _ hu ↦ by rcases mem_map.mp hu with ⟨x, -, rfl⟩; exact x.2
  have hHsub : H ⊆ N := fun _ hv ↦ by rcases mem_map.mp hv with ⟨y, -, rfl⟩; exact y.2
  have hCne : C.Nonempty := card_pos.mp
    (by rw [card_map, card_sdiff_of_subset (subset_univ A), card_univ, Fintype.card_coe]; omega)
  have hdisj : Disjoint C H := Finset.disjoint_left.mpr fun x hxC hxH ↦ by
    rcases mem_biUnion.mp (hHsub hxH) with ⟨u, huI, hux⟩
    have hux' := (G.mem_neighborFinset u x).mp hux; exact hI huI (hCsub hxC) hux'.ne hux'
  have hNcover : ∀ u ∈ C, ∀ v, G.Adj u v → v ∈ H := fun u huC v huv ↦ by
    have huI := hCsub huC
    have hvN : v ∈ N := mem_biUnion.mpr ⟨u, huI, (G.mem_neighborFinset u v).mpr huv⟩
    have huNotA : (⟨u, huI⟩ : {x : V // x ∈ I}) ∉ A := by
      rcases mem_map.mp huC with ⟨x, hx, rfl⟩; exact (mem_sdiff.mp hx).2
    exact mem_map.mpr ⟨⟨v, hvN⟩, (hcov ⟨u, huI⟩ ⟨v, hvN⟩ huv).resolve_left huNotA, rfl⟩
  have hHne : H.Nonempty := by
    obtain ⟨u, huC⟩ := hCne; obtain ⟨v, huv⟩ := hnoiso u (hCsub huC); exact ⟨v, hNcover u huC v huv⟩
  let SA : Finset S := univ.filter fun x : S ↦ x.1 ∉ A
  have hSA_eq : SA.card = (S \ A).card := card_bij (fun x _ ↦ x.1)
    (fun x hx ↦ mem_sdiff.mpr ⟨x.2, (mem_filter.mp hx).2⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
    fun x hx ↦ ⟨⟨x, (mem_sdiff.mp hx).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_sdiff.mp hx).2⟩, rfl⟩
  have himg_eq : SA.image f = B := eq_of_subset_of_card_le (fun _ hy ↦ by
      rcases mem_image.mp hy with ⟨x, hx, rfl⟩
      exact (hcov x.1 (f x) (hfadj x)).resolve_left (mem_filter.mp hx).2)
    (by rw [card_image_of_injective _ hfinj, hSA_eq]; have := card_sdiff_add_card_inter S A
        have := card_le_card (inter_subset_right (s₁ := S) (s₂ := A)); omega)
  have hex_v : ∀ v ∈ H, ∃ x : S, x.1 ∉ A ∧ (f x).1 = v := fun v hv ↦ by
    rcases mem_map.mp hv with ⟨y, hy, rfl⟩
    rcases mem_image.mp (himg_eq.symm ▸ hy) with ⟨x, hx, hfx⟩
    exact ⟨x, (mem_filter.mp hx).2, congrArg Subtype.val hfx⟩
  let g : V → V := fun v ↦ if hv : v ∈ H then (Classical.choose (hex_v v hv)).1.1 else v
  have hginj : Set.InjOn g (H : Set V) := fun v₁ hv₁ v₂ hv₂ hgeq ↦ by
    have h1 : v₁ ∈ H := hv₁; have h2 : v₂ ∈ H := hv₂; simp only [g, h1, h2, ↓reduceDIte] at hgeq
    rw [← (Classical.choose_spec (hex_v v₁ h1)).2, ← (Classical.choose_spec (hex_v v₂ h2)).2,
      show Classical.choose (hex_v v₁ h1) = Classical.choose (hex_v v₂ h2) from
        Subtype.ext (Subtype.ext hgeq)]
  have hg : ∀ v ∈ H, g v ∈ C ∧ G.Adj v (g v) := fun v hv ↦ by
    simp only [g, hv, ↓reduceDIte]; have hx := Classical.choose_spec (hex_v v hv)
    refine ⟨mem_map.mpr ⟨(Classical.choose (hex_v v hv)).1,
      mem_sdiff.mpr ⟨mem_univ _, hx.1⟩, rfl⟩, ?_⟩
    have hadj : G.Adj (Classical.choose (hex_v v hv)).1.1 (f (Classical.choose (hex_v v hv))).1 :=
      hfadj _; rw [hx.2] at hadj; exact hadj.symm
  let M : G.Subgraph :=
    { verts := (H : Set V) ∪ g '' (H : Set V)
      Adj := fun u v ↦ (u ∈ H ∧ v = g u) ∨ (v ∈ H ∧ u = g v)
      adj_sub := fun {u v} h ↦ h.elim (fun ⟨hu, hvu⟩ ↦ hvu ▸ (hg u hu).2)
        (fun ⟨hv, huv⟩ ↦ huv ▸ (hg v hv).2.symm)
      edge_vert := fun {u v} h ↦ h.elim (fun ⟨hu, _⟩ ↦ Or.inl hu)
        (fun ⟨hv, huv⟩ ↦ Or.inr ⟨v, hv, huv.symm⟩)
      symm := ⟨fun _ _ h ↦ h.symm⟩ }
  have hM : M.IsMatching := fun u hu ↦ by
    rcases hu with huH | ⟨v, hvH, rfl⟩
    · refine ⟨g u, Or.inl ⟨huH, rfl⟩, fun w hw ↦ hw.elim (fun h ↦ h.2) fun ⟨hwH, huw⟩ ↦
        absurd (huw ▸ (hg w hwH).1) (disjoint_right.mp hdisj huH)⟩
    · refine ⟨v, Or.inr ⟨hvH, rfl⟩, fun w hw ↦ hw.elim
        (fun ⟨hgH, _⟩ ↦ absurd (hg v hvH).1 (disjoint_right.mp hdisj hgH))
        (fun ⟨hwH, heq⟩ ↦ hginj hwH hvH heq.symm)⟩
  refine ⟨C, H, Computability.MyhillKernelLamport.isCrownDecomposition_iff.mpr
    ⟨hCne, hHne, disjoint_coe.mpr hdisj, hI.mono (coe_subset.mpr hCsub),
     fun c hc v hcv ↦ hNcover c hc v hcv, M, hM, Set.subset_union_left,
     fun {u v} huv ↦ huv.elim (fun ⟨hu, hv⟩ ↦ Or.inr ⟨hu, hv ▸ (hg u hu).1⟩)
       (fun ⟨hv, hu⟩ ↦ Or.inl ⟨hu ▸ (hg v hv).1, hv⟩)⟩, hCsub, hHsub⟩

end BipartiteCrown

/-! ## Section 3: Treewidth Edge Bounds, `k`-Trees, and Nice Tree Decomposition DP -/

section TreewidthDP
open Finset
private lemma two_mul_choose_succ_two (k : ℕ) : 2 * Nat.choose (k + 1) 2 = k * (k + 1) := by
  rw [show (k + 1).choose 2 = (k + 1) * k / 2 by simpa using Nat.choose_two_right (k + 1),
    mul_comm (k + 1) k]; exact Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd

private lemma card_edgeFinset_eq_induce_add_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : let _ := Classical.decEq V
    G.edgeFinset.card = (G.induce {x : V | x ≠ v}).edgeFinset.card + G.degree v := by
  classical
  have hpart := (card_filter_add_card_filter_not (s := G.edgeFinset) (p := (v ∈ ·))).symm
  have hE₁ : (G.edgeFinset.filter (v ∈ ·)).card = G.degree v := by
    rw [← G.card_incidenceFinset_eq_degree v]; congr 1; ext e
    simp [mem_incidenceFinset, mem_edgeFinset, incidenceSet]
  have hE₂ : (G.edgeFinset.filter fun e ↦ v ∉ e).card =
      (G.induce {x : V | x ≠ v}).edgeFinset.card := (card_bij (fun e _ ↦ e.map Subtype.val)
    (fun e he ↦ e.ind (fun _ _ h ↦ mem_filter.mpr ⟨G.mem_edgeFinset.mpr
      ((G.induce _).mem_edgeFinset.mp h), fun hv ↦
        let ⟨x, _, hxv⟩ := Sym2.mem_map.mp hv; x.2 hxv⟩) he)
    (fun _ _ _ _ h ↦ Sym2.map.injective Subtype.val_injective h) fun e he ↦ by
      rcases mem_filter.mp he with ⟨heG, hvne⟩; induction e using Sym2.ind with | _ a b =>
        exact ⟨s(⟨a, fun h ↦ hvne (h ▸ Sym2.mem_mk_left a b)⟩, ⟨b, fun h ↦ hvne
          (h ▸ Sym2.mem_mk_right a b)⟩),
          (G.induce _).mem_edgeFinset.mpr (G.mem_edgeFinset.mp heG), rfl⟩).symm
  omega

private lemma card_compl_singleton {V : Type*} [Fintype V] [DecidableEq V] (v : V) :
    Fintype.card ↑({x : V | x ≠ v}) = Fintype.card V - 1 := by
  rw [show Fintype.card ↑({x : V | x ≠ v}) = Fintype.card {x : V // ¬ x = v} from rfl,
    Fintype.card_subtype_compl, Fintype.card_unique (α := {x : V // x = v})]

private lemma two_mul_edgeFinset_le_of_isChordal {n : ℕ} :
    ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ},
      Fintype.card V = n → G.IsChordal → G.cliqueNum ≤ k + 1 → k ≤ n →
      2 * G.edgeFinset.card + k * (k + 1) ≤ 2 * k * n := by
  induction n with
  | zero => intro V _ G _ k hn _ _ hk; have hk0 : k = 0 := by omega
            have hE := Fintype.card_eq_zero_iff.mp hn; subst hk0
            simp [show G = ⊥ from by ext u; exact hE.elim u]
  | succ m ih =>
    intro V _ G _ k hn hch hcl hk; by_cases hkm : k = m + 1
    · subst hkm; have := G.sum_degrees_eq_twice_card_edges
      have : ∑ v : V, G.degree v ≤ (m + 1) * m := (sum_le_sum (g := fun _ ↦ m) fun v _ ↦ by
        have := G.degree_lt_card_verts v; omega).trans_eq (by simp [hn]); nlinarith
    · have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨v, -, hdeg⟩ := hch.exists_isSimplicial_degree_le_cliqueNum_sub_one; classical
      have := ih (G.induce {x : V | x ≠ v}) (by rw [card_compl_singleton, hn]; omega) (hch.induce _)
        ((G.cliqueNum_induce_le _).trans hcl) (by omega)
      have := card_edgeFinset_eq_induce_add_degree G v
      have : 2 * k * (m + 1) = 2 * k * m + 2 * k := (by ring); omega

/-- Edge upper bound for bounded-treewidth graphs: `|E(G)| ≤ k |V(G)| - C(k + 1, 2)`. -/
theorem card_edgeFinset_le_of_hasTreewidthLe {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (htw : G.HasTreewidthLe k) (hk : k ≤ Fintype.card V) :
    G.edgeFinset.card ≤ k * Fintype.card V - Nat.choose (k + 1) 2 := by
  classical
  obtain ⟨H, hGH, hHch, hHcl⟩ := hasTreewidthLe_iff_exists_isChordal_supergraph.mp htw
  have := two_mul_edgeFinset_le_of_isChordal H rfl hHch hHcl hk
  have := card_le_card (edgeFinset_mono hGH); have := two_mul_choose_succ_two k
  have : 2 * k * Fintype.card V = 2 * (k * Fintype.card V) := (by ring); omega

/-- Unconditional treewidth edge upper bound at `k = G.treewidth`. -/
theorem card_edgeFinset_le_treewidth_bound {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.edgeFinset.card ≤ G.treewidth * Fintype.card V - Nat.choose (G.treewidth + 1) 2 :=
  card_edgeFinset_le_of_hasTreewidthLe G.hasTreewidthLe_treewidth (by
    have := G.treewidth_le_natCard_sub_one; rw [Nat.card_eq_fintype_card] at this; omega)

/-- Every `k`-tree is chordal and has clique number `k + 1`. -/
theorem isChordal_and_cliqueNum_of_isKTree {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hG : G.IsKTree k) : G.IsChordal ∧ G.cliqueNum = k + 1 := by
  classical
  let _ := Fintype.ofFinite V
  suffices h : ∀ (n : ℕ) {W : Type _} [Fintype W] (H : SimpleGraph W),
      Fintype.card W = n → H.IsKTree k → H.IsChordal ∧ H.cliqueNum = k + 1 from h _ G rfl hG
  intro n; induction n with
  | zero => intro W _ H hn hH; have := hH.card_ge; rw [Nat.card_eq_fintype_card, hn] at this; omega
  | succ m ih =>
    intro W _ H hn hH; have := hH.card_ge; rw [Nat.card_eq_fintype_card, hn] at this
    by_cases hbase : m + 1 = k + 1
    · rcases isKTree_iff.mp hH with ⟨_, rfl⟩ | ⟨hlt, _⟩
      · exact ⟨isChordal_top, by rw [cliqueNum_top, Nat.card_eq_fintype_card, hn, hbase]⟩
      · rw [Nat.card_eq_fintype_card, hn] at hlt; omega
    · obtain ⟨v, U, hUadj, hUcard, hUcl, hH'⟩ :=
        hH.exists_elim_step (by rw [Nat.card_eq_fintype_card, hn]; omega)
      obtain ⟨hch', _⟩ :=
        ih (H.induce {x : W | x ≠ v}) (by rw [card_compl_singleton, hn]; omega) hH'
      have hvU : v ∉ U := fun h ↦ H.ne_of_adj ((hUadj v).mpr h) rfl
      refine ⟨(tfae_isChordal.out 1 3).mpr fun S hSne ↦ ?_, le_antisymm ?_ ?_⟩
      · by_cases hvS : v ∈ S
        · exact ⟨⟨v, hvS⟩, fun a ha b hb hab ↦
            hUcl ((hUadj _).mp ha) ((hUadj _).mp hb) (Subtype.coe_ne_coe.mpr hab)⟩
        · let S' : Set ↑({x : W | x ≠ v}) := {x | x.1 ∈ S}; obtain ⟨w, hwS⟩ := hSne
          have _ : Nonempty S' := ⟨⟨⟨w, fun h ↦ hvS (h ▸ hwS)⟩, hwS⟩⟩
          obtain ⟨⟨s, hsS⟩, hsimp⟩ := (hch'.induce S').exists_isSimplicial
          exact ⟨⟨s.1, hsS⟩, fun a ha b hb hab ↦ hsimp (x := ⟨⟨a.1, fun h ↦ hvS (h ▸ a.2)⟩, a.2⟩)
            ha (y := ⟨⟨b.1, fun h ↦ hvS (h ▸ b.2)⟩, b.2⟩) hb
            fun h ↦ hab (Subtype.ext (congrArg (fun z : S' ↦ z.1.1) h))⟩
      · obtain ⟨t, ht⟩ := H.exists_isNClique_cliqueNum; rw [← ht.2]
        by_cases hv : v ∈ t
        · have hle := card_le_card (show t ⊆ insert v U from fun w hw ↦
            if hwv : w = v then hwv ▸ mem_insert_self v U
            else mem_insert_of_mem ((hUadj w).mp (ht.1 hv hw (Ne.symm hwv))))
          rw [card_insert_of_notMem hvU, hUcard] at hle; omega
        · let t' : Finset ↑({x : W | x ≠ v}) := t.attach.map ⟨fun x ↦ ⟨x.1, fun h ↦ hv (h ▸ x.2)⟩,
            fun _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)⟩
          have ht'cl : (H.induce {x : W | x ≠ v}).IsClique (t' : Set _) := fun a ha b hb hab ↦ by
            rcases mem_map.mp (mem_coe.mp ha) with ⟨x, _, rfl⟩
            rcases mem_map.mp (mem_coe.mp hb) with ⟨y, _, rfl⟩
            exact ht.1 x.2 y.2 fun h ↦ hab (Subtype.ext h)
          have := ht'cl.card_le_cliqueNum; simp only [t', card_map, card_attach] at this; omega
      · have hcl_ins : H.IsClique ((insert v U : Finset W) : Set W) := fun a ha b hb hab ↦ by
          rcases mem_insert.mp (mem_coe.mp ha) with rfl | haU <;>
            rcases mem_insert.mp (mem_coe.mp hb) with rfl | hbU <;>
            [exact absurd rfl hab; exact (hUadj b).mpr hbU;
             exact ((hUadj a).mpr haU).symm; exact hUcl haU hbU hab]
        have := hcl_ins.card_le_cliqueNum; rwa [card_insert_of_notMem hvU, hUcard] at this

/-- Every `k`-tree has treewidth equal to `k`. -/
theorem treewidth_eq_of_isKTree {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hG : G.IsKTree k) : G.treewidth = k := by
  obtain ⟨hch, hcl⟩ := isChordal_and_cliqueNum_of_isKTree hG
  rw [hch.treewidth_eq_cliqueNum_sub_one, hcl]; omega

/-! ### Bottom-Up Independent-Set DP on Nice Tree Decompositions -/

/-- Join combination for `WithBot ℕ` independent-set DP values. -/
def joinIndepVal (k : ℕ) : WithBot ℕ → WithBot ℕ → WithBot ℕ
  | some a, some b => some (a + b - k) | _, _ => ⊥

/-- Definitional unfolding of `joinIndepVal`. -/
lemma joinIndepVal_def (k : ℕ) (x y : WithBot ℕ) : joinIndepVal k x y =
    match x, y with | some a, some b => some (a + b - k) | _, _ => ⊥ := by rfl

/-- Value of `joinIndepVal` on two finite entries. -/
@[simp, grind =] lemma joinIndepVal_coe (k a b : ℕ) :
    joinIndepVal k (a : WithBot ℕ) (b : WithBot ℕ) = ((a + b - k : ℕ) : WithBot ℕ) := by rfl

/-- `joinIndepVal` is `⊥` when the left argument is `⊥`. -/
@[simp, grind =] lemma joinIndepVal_bot_left (k : ℕ) (y : WithBot ℕ) :
    joinIndepVal k ⊥ y = ⊥ := by rfl

/-- `joinIndepVal` is `⊥` when the right argument is `⊥`. -/
@[simp, grind =] lemma joinIndepVal_bot_right (k : ℕ) (x : WithBot ℕ) :
    joinIndepVal k x ⊥ = ⊥ := by cases x <;> rfl

private abbrev bagSub {V I : Type*} {T : SimpleGraph I} (hT : T.IsTree) (r : I) (X : I → Set V)
    (t : I) : Set V := belowBagSet hT r X t ∪ X t

/-- Exact independent-set DP value at node `t` and bag subset `S` of a nice tree decomposition. -/
noncomputable def niceTreeIndepDP {V I : Type*} [Fintype V] (G : SimpleGraph V) (T : SimpleGraph I)
    (X : I → Set V) (r : I) (hNice : G.IsNiceTreeDecomposition T X r) (t : I) (S : Finset V) :
    WithBot ℕ :=
  (@filter (Finset V) (fun A ↦ (A : Set V) ⊆ belowBagSet hNice.isTree r X t ∪ X t ∧
    G.IsIndepSet (A : Set V) ∧ (A : Set V) ∩ X t = (S : Set V))
    (Classical.decPred _) univ).sup fun A ↦ (A.card : WithBot ℕ)

/-- Definitional unfolding of `niceTreeIndepDP`. -/
lemma niceTreeIndepDP_def {V I : Type*} [Fintype V] (G : SimpleGraph V) (T : SimpleGraph I)
    (X : I → Set V) (r : I) (hNice : G.IsNiceTreeDecomposition T X r) (t : I) (S : Finset V) :
    niceTreeIndepDP G T X r hNice t S =
      (@filter (Finset V) (fun A ↦ (A : Set V) ⊆ belowBagSet hNice.isTree r X t ∪ X t ∧
        G.IsIndepSet (A : Set V) ∧ (A : Set V) ∩ X t = (S : Set V))
        (Classical.decPred _) univ).sup fun A ↦ (A.card : WithBot ℕ) := by rfl

private lemma dp_le_iff {V I : Type*} [Fintype V] {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} {r : I} (hNice : G.IsNiceTreeDecomposition T X r) (t : I) (S : Finset V)
    (z : WithBot ℕ) : niceTreeIndepDP G T X r hNice t S ≤ z ↔
      ∀ A : Finset V, (A : Set V) ⊆ bagSub hNice.isTree r X t → G.IsIndepSet (A : Set V) →
        (A : Set V) ∩ X t = (S : Set V) → (A.card : WithBot ℕ) ≤ z := by
  simp only [niceTreeIndepDP, bagSub, Finset.sup_le_iff, mem_filter, mem_univ, true_and, and_imp]

private lemma coe_le_dp {V I : Type*} [Fintype V] {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} {r : I} (hNice : G.IsNiceTreeDecomposition T X r) {t : I} {S A : Finset V}
    (hsub : (A : Set V) ⊆ bagSub hNice.isTree r X t) (hind : G.IsIndepSet (A : Set V))
    (hinter : (A : Set V) ∩ X t = (S : Set V)) :
    (A.card : WithBot ℕ) ≤ niceTreeIndepDP G T X r hNice t S :=
  le_sup (f := fun B : Finset V ↦ (B.card : WithBot ℕ))
    ((@mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨mem_univ A, hsub, hind, hinter⟩)

private lemma exists_valid_of_dp_eq {V I : Type*} [Fintype V] {G : SimpleGraph V}
    {T : SimpleGraph I} {X : I → Set V} {r : I} (hNice : G.IsNiceTreeDecomposition T X r)
    {t : I} {S : Finset V} {n : ℕ} (h : niceTreeIndepDP G T X r hNice t S = (n : WithBot ℕ)) :
    ∃ A : Finset V, (A : Set V) ⊆ bagSub hNice.isTree r X t ∧ G.IsIndepSet (A : Set V) ∧
      (A : Set V) ∩ X t = (S : Set V) ∧ A.card = n := by
  unfold niceTreeIndepDP at h
  set F := @filter (Finset V) (fun A ↦ (A : Set V) ⊆ bagSub hNice.isTree r X t ∧
    G.IsIndepSet (A : Set V) ∧ (A : Set V) ∩ X t = (S : Set V)) (Classical.decPred _) univ
  have hFne : F.Nonempty := nonempty_iff_ne_empty.mpr fun he ↦ by rw [he, sup_empty] at h; cases h
  obtain ⟨A, hAF, hAmax⟩ := exists_mem_eq_sup F hFne (fun A ↦ (A.card : WithBot ℕ))
  rw [h] at hAmax; rcases (@mem_filter _ _ (Classical.decPred _) _ _).mp hAF with ⟨-, h1, h2, h3⟩
  exact ⟨A, h1, h2, h3, WithBot.coe_injective hAmax.symm⟩

private lemma not_adj_below {V I : Type*} {G : SimpleGraph V} {T : SimpleGraph I} {X : I → Set V}
    {r t : I} (hTD : G.IsTreeDecomposition T X) {u v : V} (hu : u ∈ belowBagSet hTD.isTree r X t)
    (hv : v ∉ belowBagSet hTD.isTree r X t) (hvX : v ∉ X t) : ¬ G.Adj u v := fun hadj ↦ by
  obtain ⟨s, hus, hvs⟩ := hTD.exists_bag_of_adj hadj
  obtain ⟨hs_sec, hs_ne⟩ := hTD.mem_sector_ne_of_mem_belowBagSet hu hus
  exact hv ((mem_belowBagSet_iff hTD.isTree).mpr ⟨⟨s, hs_sec, hs_ne, hvs⟩, hvX⟩)

/-- Exact base-node transition for `niceTreeIndepDP`. -/
theorem niceTreeIndepDP_base {V I : Type*} [Fintype V] {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} {r t : I} (hNice : G.IsNiceTreeDecomposition T X r)
    (hbase : IsBaseNode hNice.isTree r X t) (S : Finset V) :
    (S = ∅ → niceTreeIndepDP G T X r hNice t S = ((0 : ℕ) : WithBot ℕ)) ∧
    (S ≠ ∅ → niceTreeIndepDP G T X r hNice t S = ⊥) := by
  have hXt := hbase.2.2; have hbel := hbase.belowBagSet_eq_empty
  refine ⟨fun hS ↦ hS ▸ le_antisymm ((dp_le_iff _ _ _ _).mpr fun A hsub _ _ ↦ by
      rw [bagSub, hbel, hXt, Set.union_empty, Set.subset_empty_iff] at hsub
      simp [coe_eq_empty.mp hsub]) (coe_le_dp hNice (A := ∅) (by simp [bagSub, hbel, hXt])
      (by simp) (by simp [hXt])), fun hS ↦ by
    rw [← le_bot_iff, dp_le_iff]; intro A _ _ hinter
    rw [hXt, Set.inter_empty] at hinter; exact absurd (coe_eq_empty.mp hinter.symm) hS⟩

/-- Exact introduce-node transition for `niceTreeIndepDP`. -/
theorem niceTreeIndepDP_introduce {V I : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {T : SimpleGraph I} {X : I → Set V} {r t c : I} {u : V}
    (hNice : G.IsNiceTreeDecomposition T X r) (hc : ∀ c', hNice.isTree.IsChild r t c' ↔ c' = c)
    (hu : u ∉ X c) (hX : X t = insert u (X c)) (S : Finset V) :
    ((S : Set V) ⊆ X t → G.IsIndepSet (S : Set V) → niceTreeIndepDP G T X r hNice t S =
      if u ∈ S then niceTreeIndepDP G T X r hNice c (S.erase u) + (1 : ℕ)
      else niceTreeIndepDP G T X r hNice c S) ∧
    (¬ ((S : Set V) ⊆ X t ∧ G.IsIndepSet (S : Set V)) →
      niceTreeIndepDP G T X r hNice t S = ⊥) := by
  classical
  have hbel := IsIntroduceNode.belowBagSet_eq hNice.isTreeDecomposition hc hX
  have hu_nb : u ∉ belowBagSet hNice.isTree r X c := fun h ↦
    ((mem_belowBagSet_iff hNice.isTree).mp (hbel ▸ h)).2 (hX ▸ Set.mem_insert u _)
  constructor
  · intro hSX hSind; split_ifs with huS
    · refine le_antisymm ((dp_le_iff _ _ _ _).mpr fun A hsub hind hinter ↦ ?_) ?_
      · have huA : u ∈ A := mem_coe.mp (hinter.symm ▸ mem_coe.mpr huS).1
        rw [← card_erase_add_one huA, Nat.cast_add]; gcongr
        exact coe_le_dp hNice (t := c) (S := S.erase u) (A := A.erase u) (fun v hv ↦ by
          simp only [bagSub, mem_coe, mem_erase, Set.mem_union] at hv ⊢; grind)
          (hind.mono (coe_subset.mpr (erase_subset u A))) (by ext v; simp only [Set.ext_iff,
            Set.mem_inter_iff, mem_coe, mem_erase, hX, Set.mem_insert_iff] at hinter ⊢; grind)
      · cases hdp : niceTreeIndepDP G T X r hNice c (S.erase u) using WithBot.recBotCoe with
        | bot => rw [WithBot.bot_add]; exact bot_le
        | coe n =>
          obtain ⟨B, hBsub, hBind, hBinter, hBcard⟩ := exists_valid_of_dp_eq hNice hdp
          have huB : u ∉ B := fun h ↦ (hBsub h).elim hu_nb hu
          have hBm : ∀ {w}, w ∈ B → w ∈ X c → w ∈ S := fun hwB hwXc ↦ mem_of_mem_erase
            (mem_coe.mp (show _ ∈ (S.erase u : Set V) from hBinter ▸ ⟨mem_coe.mpr hwB, hwXc⟩))
          have hle := coe_le_dp hNice (t := t) (S := S) (A := insert u B) (fun v hv ↦ by
              simp only [Set.subset_def, bagSub, mem_coe, mem_insert, hX, Set.mem_union,
                Set.mem_insert_iff] at hBsub hv ⊢; grind) (fun a ha b hb hab ↦ by
              rcases mem_insert.mp (mem_coe.mp ha) with rfl | haB <;>
                rcases mem_insert.mp (mem_coe.mp hb) with rfl | hbB
              · exact absurd rfl hab
              · exact (hBsub hbB).elim (fun h hadj ↦ not_adj_below hNice.isTreeDecomposition h
                  hu_nb hu hadj.symm) fun h ↦ hSind (mem_coe.mpr huS) (mem_coe.mpr (hBm hbB h)) hab
              · exact (hBsub haB).elim (fun h ↦ not_adj_below hNice.isTreeDecomposition h hu_nb hu)
                  fun h ↦ hSind (mem_coe.mpr (hBm haB h)) (mem_coe.mpr huS) hab
              · exact hBind haB hbB hab) (by ext v; simp only [Set.ext_iff, Set.mem_inter_iff,
                mem_coe, mem_insert, mem_erase, hX, Set.mem_insert_iff] at hBinter ⊢; grind)
          rwa [card_insert_of_notMem huB, hBcard] at hle
    · refine le_antisymm ((dp_le_iff _ _ _ _).mpr fun A hsub hind hinter ↦ coe_le_dp hNice
          (fun v hv ↦ (hsub hv).elim (fun h ↦ Or.inl (hbel ▸ h)) fun h ↦ Or.inr
            ((Set.mem_insert_iff.mp (hX ▸ h)).resolve_left fun hvu : v = u ↦ huS (mem_coe.mp
              (hinter ▸ ⟨hvu ▸ mem_coe.mpr hv, hX ▸ Set.mem_insert u _⟩)))) hind (by
            ext v; simp only [Set.ext_iff, Set.mem_inter_iff, mem_coe, hX,
              Set.mem_insert_iff] at hinter ⊢; grind))
        ((dp_le_iff _ _ _ _).mpr fun A hsub hind hinter ↦ coe_le_dp hNice (fun v hv ↦ (hsub hv).elim
          (fun h ↦ Or.inl (hbel ▸ h)) fun h ↦ Or.inr (hX ▸ Set.mem_insert_of_mem u h)) hind (by
            ext v; simp only [Set.subset_def, Set.ext_iff, Set.mem_inter_iff, mem_coe, bagSub,
              Set.mem_union, hX, Set.mem_insert_iff] at hsub hinter ⊢; grind))
  · intro hcond; rw [← le_bot_iff, dp_le_iff]; exact fun A _ hi ht ↦
      absurd ⟨ht ▸ Set.inter_subset_right, ht ▸ hi.mono Set.inter_subset_left⟩ hcond

/-- Exact forget-node transition for `niceTreeIndepDP`. -/
theorem niceTreeIndepDP_forget {V I : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {T : SimpleGraph I} {X : I → Set V} {r t c : I} {u : V}
    (hNice : G.IsNiceTreeDecomposition T X r) (hc : ∀ c', hNice.isTree.IsChild r t c' ↔ c' = c)
    (hu : u ∉ X t) (hX : X c = insert u (X t)) (S : Finset V) :
    ((S : Set V) ⊆ X t → niceTreeIndepDP G T X r hNice t S =
      max (niceTreeIndepDP G T X r hNice c S) (niceTreeIndepDP G T X r hNice c (insert u S))) ∧
    (¬ (S : Set V) ⊆ X t → niceTreeIndepDP G T X r hNice t S = ⊥) := by
  classical
  have hbel := IsForgetNode.belowBagSet_eq_insert hNice.isTreeDecomposition hc hu hX
  have hunion : bagSub hNice.isTree r X t = bagSub hNice.isTree r X c := by
    rw [bagSub, bagSub, hbel, hX]; ext; simp [or_left_comm, or_comm]
  constructor
  · intro hSX; refine le_antisymm ((dp_le_iff _ _ _ _).mpr fun A hsub hind hinter ↦ ?_) (max_le
      ((dp_le_iff _ _ _ _).mpr fun A hsub hind hinter ↦ coe_le_dp hNice (hunion.symm ▸ hsub) hind
        (by ext v; simp only [Set.subset_def, Set.ext_iff, Set.mem_inter_iff, mem_coe, hX,
          Set.mem_insert_iff] at hSX hinter ⊢; grind))
      ((dp_le_iff _ _ _ _).mpr fun A hsub hind hinter ↦ coe_le_dp hNice (hunion.symm ▸ hsub) hind
        (by ext v; simp only [Set.subset_def, Set.ext_iff, Set.mem_inter_iff, mem_coe, mem_insert,
          hX, Set.mem_insert_iff] at hSX hinter ⊢; grind)))
    by_cases huA : u ∈ A
    · exact (coe_le_dp hNice (hunion ▸ hsub) hind (by rw [hX,
        Set.inter_insert_of_mem (mem_coe.mpr huA), hinter, coe_insert])).trans (le_max_right _ _)
    · exact (coe_le_dp hNice (hunion ▸ hsub) hind
        (by rw [hX, Set.inter_insert_of_notMem huA, hinter])).trans (le_max_left _ _)
  · intro hSX; rw [← le_bot_iff, dp_le_iff]
    exact fun A _ _ h ↦ absurd (h ▸ Set.inter_subset_right) hSX

/-- Exact join-node transition for `niceTreeIndepDP`. -/
theorem niceTreeIndepDP_join {V I : Type*} [Fintype V] {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} {r t c₁ c₂ : I} (hNice : G.IsNiceTreeDecomposition T X r) (hne : c₁ ≠ c₂)
    (hc : ∀ c, hNice.isTree.IsChild r t c ↔ c = c₁ ∨ c = c₂) (hX₁ : X t = X c₁) (hX₂ : X t = X c₂)
    (S : Finset V) : niceTreeIndepDP G T X r hNice t S = joinIndepVal S.card
      (niceTreeIndepDP G T X r hNice c₁ S) (niceTreeIndepDP G T X r hNice c₂ S) := by
  classical
  let B := bagSub hNice.isTree r X
  have hc₁ := (hc c₁).mpr (Or.inl rfl); have hc₂ := (hc c₂).mpr (Or.inr rfl)
  have hbel := IsJoinNode.belowBagSet_eq_union hNice.isTreeDecomposition hc hX₁ hX₂
  have hdisj := IsJoinNode.disjoint_belowBagSet hNice.isTreeDecomposition hc₁ hc₂ hne
  have hfilt : ∀ {c : I} {A : Finset V}, X t = X c → (A : Set V) ∩ X t = (S : Set V) →
      ((A.filter (· ∈ B c) : Finset V) : Set V) ∩ X c = (S : Set V) := fun hXc hi ↦ by
    ext v; simp only [Set.ext_iff, Set.mem_inter_iff, mem_coe, mem_filter, B, bagSub,
      Set.mem_union] at *; grind
  have hproj : ∀ {c : I} {A : Finset V}, X t = X c → G.IsIndepSet (A : Set V) →
      (A : Set V) ∩ X t = (S : Set V) → ((A.filter (· ∈ B c)).card : WithBot ℕ) ≤
        niceTreeIndepDP G T X r hNice c S := fun hXc hind hi ↦ coe_le_dp hNice
    (fun _ hv ↦ (mem_filter.mp (mem_coe.mp hv)).2)
    (hind.mono (coe_subset.mpr (filter_subset _ _))) (hfilt hXc hi)
  have hinter_eq : ∀ {A₁ A₂ : Finset V}, (A₁ : Set V) ⊆ B c₁ → (A₂ : Set V) ⊆ B c₂ →
      (A₁ : Set V) ∩ X c₁ = (S : Set V) → (A₂ : Set V) ∩ X c₂ = (S : Set V) → A₁ ∩ A₂ = S :=
    fun h1s h2s h1i h2i ↦ by
      have := fun v (h : v ∈ belowBagSet hNice.isTree r X c₁) ↦ Set.disjoint_left.mp hdisj h
      ext v; simp only [Set.subset_def, Set.ext_iff, Set.mem_inter_iff, mem_coe, mem_inter, B,
        bagSub, Set.mem_union] at h1s h2s h1i h2i ⊢; grind
  cases h1 : niceTreeIndepDP G T X r hNice c₁ S using WithBot.recBotCoe with
  | bot => rw [joinIndepVal_bot_left, ← le_bot_iff, dp_le_iff]; exact fun _ _ hi ht ↦
      absurd (le_bot_iff.mp (h1 ▸ hproj hX₁ hi ht)) WithBot.coe_ne_bot
  | coe a => cases h2 : niceTreeIndepDP G T X r hNice c₂ S using WithBot.recBotCoe with
    | bot => rw [joinIndepVal_bot_right, ← le_bot_iff, dp_le_iff]; exact fun _ _ hi ht ↦
        absurd (le_bot_iff.mp (h2 ▸ hproj hX₂ hi ht)) WithBot.coe_ne_bot
    | coe b =>
      change niceTreeIndepDP G T X r hNice t S = ((a + b - S.card : ℕ) : WithBot ℕ)
      refine le_antisymm ((dp_le_iff _ _ _ _).mpr fun A hsub hind hinter ↦ ?_) ?_
      · let A₁ := A.filter (· ∈ B c₁); let A₂ := A.filter (· ∈ B c₂)
        have hle₁ : A₁.card ≤ a := WithBot.coe_le_coe.mp (h1 ▸ hproj hX₁ hind hinter)
        have hle₂ : A₂.card ≤ b := WithBot.coe_le_coe.mp (h2 ▸ hproj hX₂ hind hinter)
        have hA_eq : A = A₁ ∪ A₂ := by ext v; simp only [A₁, A₂, B, bagSub, Set.subset_def,
          mem_union, mem_filter, mem_coe, Set.mem_union, hbel] at hsub ⊢; grind
        have hcu := card_union_add_card_inter A₁ A₂
        rw [← hA_eq, hinter_eq (fun _ hv ↦ (mem_filter.mp (mem_coe.mp hv)).2) (fun _ hv ↦
          (mem_filter.mp (mem_coe.mp hv)).2) (hfilt hX₁ hinter) (hfilt hX₂ hinter)] at hcu
        exact Nat.cast_le.mpr (by omega)
      · obtain ⟨A₁, hA₁s, hA₁i, hA₁int, hA₁c⟩ := exists_valid_of_dp_eq hNice h1
        obtain ⟨A₂, hA₂s, hA₂i, hA₂int, hA₂c⟩ := exists_valid_of_dp_eq hNice h2
        have hcross : ∀ {u v : V}, u ∈ A₁ → v ∈ A₂ → u ≠ v → ¬ G.Adj u v := fun hu1 hv2 huv ↦
          (hA₁s hu1).elim (fun hub ↦ (hA₂s hv2).elim
            (fun hvb ↦ IsJoinNode.not_adj_belowBagSet hNice.isTreeDecomposition hc₁ hc₂ hne hub hvb)
            fun hvx ↦ hA₁i hu1 (hA₁int.symm.subset (hA₂int.subset ⟨mem_coe.mpr hv2, hvx⟩)).1 huv)
            fun hux ↦ hA₂i (hA₂int.symm.subset (hA₁int.subset ⟨mem_coe.mpr hu1, hux⟩)).1 hv2 huv
        have hle := coe_le_dp hNice (t := t) (S := S) (A := A₁ ∪ A₂) (fun v hv ↦ by
            simp only [Set.subset_def, mem_coe, mem_union, bagSub, Set.mem_union, hbel]
              at hA₁s hA₂s hv ⊢; grind) (fun u hu v hv huv ↦ by
            rcases mem_union.mp (mem_coe.mp hu) with hu1 | hu2 <;>
              rcases mem_union.mp (mem_coe.mp hv) with hv1 | hv2 <;>
              [exact hA₁i hu1 hv1 huv; exact hcross hu1 hv2 huv;
               exact fun hadj ↦ hcross hv1 hu2 huv.symm hadj.symm; exact hA₂i hu2 hv2 huv])
          (by ext v; simp only [Set.ext_iff, Set.mem_inter_iff, mem_coe, mem_union]
                at hA₁int hA₂int ⊢; grind)
        have hcu := card_union_add_card_inter A₁ A₂
        rw [hinter_eq hA₁s hA₂s hA₁int hA₂int, hA₁c, hA₂c] at hcu
        rwa [show (A₁ ∪ A₂).card = a + b - S.card by omega] at hle

/-- Root optimality of `niceTreeIndepDP`: at the empty root bag `r`, `niceTreeIndepDP ... r ∅`
equals `G.indepNum` in `WithBot ℕ`. -/
theorem niceTreeIndepDP_root_eq_indepNum {V I : Type*} [Fintype V] {G : SimpleGraph V}
    {T : SimpleGraph I} {X : I → Set V} {r : I} (hNice : G.IsNiceTreeDecomposition T X r) :
    niceTreeIndepDP G T X r hNice r ∅ = (G.indepNum : WithBot ℕ) := by
  classical
  have hXr := hNice.bag_root_eq_empty
  have hbel := hNice.isTreeDecomposition.belowBagSet_root_of_bag_eq_empty hXr
  refine le_antisymm ((dp_le_iff _ _ _ _).mpr fun _ _ hind _ ↦
    WithBot.coe_le_coe.mpr hind.card_le_indepNum) ?_
  obtain ⟨A, hA⟩ := G.exists_isNIndepSet_indepNum
  simpa [hA.2] using coe_le_dp hNice (A := A) (by simp [bagSub, hbel]) hA.1 (by simp [hXr])

/-- Bundled treewidth, `k`-tree edge bound, and nice tree decomposition independent-set DP. -/
theorem niceTreeDecomposition_kTree_edgeUpperBound {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ((∀ {W : Type*} [Fintype W] {T : SimpleGraph W}, T.IsTree → 2 ≤ Fintype.card W →
        T.treewidth = 1) ∧ (∀ n : ℕ, (completeGraph (Fin n)).treewidth = n - 1)) ∧
    (∀ k : ℕ, G.HasTreewidthLe k → k ≤ Fintype.card V →
      G.edgeFinset.card ≤ k * Fintype.card V - Nat.choose (k + 1) 2) ∧
    (G.edgeFinset.card ≤ G.treewidth * Fintype.card V - Nat.choose (G.treewidth + 1) 2) ∧
    (∀ k : ℕ, G.IsKTree k →
      G.treewidth = k ∧ G.edgeFinset.card = k * Fintype.card V - Nat.choose (k + 1) 2) ∧
    (∃ (n : ℕ) (T : SimpleGraph (Fin n)) (X : Fin n → Set V) (r : Fin n)
        (hNice : G.IsNiceTreeDecomposition T X r),
      G.IsTreeDecompositionOfWidthLe T X G.treewidth ∧
        niceTreeIndepDP G T X r hNice r ∅ = (G.indepNum : WithBot ℕ)) := by
  obtain ⟨n, T, X, r, hNice, hW⟩ := G.exists_isNice_treewidth
  refine ⟨⟨fun {W} _ {T} hT hcard ↦ ?_, SimpleGraph.treewidth_completeGraph_fin⟩,
    @card_edgeFinset_le_of_hasTreewidthLe V _ G _, card_edgeFinset_le_treewidth_bound G,
    fun k hK ↦ ⟨treewidth_eq_of_isKTree hK, ?_⟩,
    ⟨n, T, X, r, hNice, hW, niceTreeIndepDP_root_eq_indepNum hNice⟩⟩
  · rw [SimpleGraph.treewidth_eq_one_iff]
    refine ⟨hT.isAcyclic, fun hbot ↦ ?_⟩
    have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨u, v, huv⟩ := exists_pair_ne W; obtain ⟨p⟩ := hT.1 u v
    cases p with | nil => exact huv rfl | cons hadj _ => rw [hbot] at hadj; exact hadj
  · have := hK.two_mul_card_edgeFinset; have := two_mul_choose_succ_two k
    have : 2 * k * Fintype.card V = 2 * (k * Fintype.card V) := (by ring); omega

end TreewidthDP
end SimpleGraph

namespace Computability

open SimpleGraph Finset

/-- Positive and negative witnesses for crown decompositions (`K_{1,3}` vs `K_3`), half-integral
fractional vertex cover optimality on `K_3`, Buss high-degree set on `K_4`, the
`FPT ↔ Decidable + Kernel` equivalence on `{p : Bool × ℕ | p.1 = true}`, and `K_4`. -/
theorem vertexCover_crownReduction_fpt_witness :
    let star : SimpleGraph (Fin 4) :=
      { Adj := fun u v ↦ (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0), symm := ⟨fun _ _ h ↦ h.symm⟩,
        loopless := ⟨fun _ h ↦ by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact h rfl⟩ }
    (MyhillKernelLamport.IsCrownDecomposition star ({1, 2, 3} : Set (Fin 4)) ({0} : Set (Fin 4)) ∧
      star.vertexCoverNum = 1) ∧
    (∀ C H : Finset (Fin 3),
      ¬ MyhillKernelLamport.IsCrownDecomposition (completeGraph (Fin 3)) (C : Set (Fin 3))
          (H : Set (Fin 3))) ∧
    (MyhillKernelLamport.IsFractionalVertexCover (⊤ : SimpleGraph (Fin 3)) (fun _ ↦ (1 / 2 : ℚ)) ∧
      (∀ y : Fin 3 → ℚ, MyhillKernelLamport.IsFractionalVertexCover (⊤ : SimpleGraph (Fin 3)) y →
        ∑ _ : Fin 3, (1 / 2 : ℚ) ≤ ∑ v : Fin 3, y v) ∧
      (∑ _ : Fin 3, (1 / 2 : ℚ)) = 3 / 2) ∧
    (let L : Set (Bool × ℕ) := {p | p.1 = true}
     let ea := Computability.encodeParam Computability.encodeBool
     L.Nonempty ∧ Lᶜ.Nonempty ∧ Computability.InFPT ea Prod.snd L ∧
       IsTM2Decidable ea L ∧ HasComputableKernel ea Prod.snd L) ∧
    ((completeGraph (Fin 4)).treewidth = 3 ∧ (completeGraph (Fin 4)).IsKTree 3 ∧
      (completeGraph (Fin 4)).edgeFinset.card = 6 ∧
      MyhillKernelLamport.bussHighDegreeSet (completeGraph (Fin 4)) 2 = univ) := by
  classical
  intro star
  have h01 : star.Adj 0 1 := Or.inl ⟨rfl, by decide⟩
  let M := star.subgraphOfAdj h01
  have hcr : MyhillKernelLamport.IsCrownDecomposition star
      (({1, 2, 3} : Finset (Fin 4)) : Set (Fin 4)) (({0} : Finset (Fin 4)) : Set (Fin 4)) := by
    rw [MyhillKernelLamport.isCrownDecomposition_iff]
    refine ⟨⟨1, by decide⟩, ⟨0, by decide⟩,
      Set.disjoint_left.mpr fun x hx ↦ by fin_cases x <;> simp at hx ⊢,
      fun u hu v hv _ hadj ↦ by fin_cases u <;> fin_cases v <;> simp_all [star],
      fun c hc v hcv ↦ by fin_cases c <;> fin_cases v <;> simp_all [star],
      M, Subgraph.IsMatching.subgraphOfAdj h01, fun x hx ↦ by
        rw [coe_singleton, Set.mem_singleton_iff] at hx; subst hx
        exact Subgraph.Adj.fst_mem ((star.subgraphOfAdj_adj h01 0 1).mpr rfl),
      fun {u v} huv ↦ by
        rw [star.subgraphOfAdj_adj] at huv
        rcases Sym2.eq_iff.mp huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  have hcr' : MyhillKernelLamport.IsCrownDecomposition star
      ({1, 2, 3} : Set (Fin 4)) ({0} : Set (Fin 4)) := by
    simpa [coe_insert, coe_singleton] using hcr
  refine ⟨⟨hcr', ?_⟩, ?_, ?_, ?_, ?_⟩
  · have hvc := MyhillKernelLamport.crown_vertexCoverNum_eq star hcr
    have hz : (star.induce {v : Fin 4 | v ∉ ({1, 2, 3} : Finset (Fin 4)) ∧
        v ∉ ({0} : Finset (Fin 4))}).vertexCoverNum = 0 := by
      rw [vertexCoverNum_eq_zero]; ext ⟨x, hx⟩; fin_cases x <;> simp at hx
    rw [hvc, hz, add_zero]; rfl
  · intro C H hcr3
    rcases MyhillKernelLamport.isCrownDecomposition_iff.mp hcr3 with
      ⟨⟨c, hc⟩, -, hdisj, hCind, hNC, M3, hM3, hHM3, hMe3⟩
    have hC1 : C.card ≤ 1 := card_le_one.mpr fun a ha b hb ↦ by
      by_contra h; exact hCind ha hb h h
    have hH2 : 2 ≤ H.card := by
      simpa [card_erase_of_mem (mem_univ c)] using card_le_card
        (show univ.erase c ⊆ H from fun v hv ↦ hNC c hc v (mem_erase.mp hv).1.symm)
    have hpair : ∀ h ∈ H, ∃ u ∈ C, M3.Adj h u := fun h hh ↦
      let ⟨u, hhu, _⟩ := hM3 (hHM3 hh)
      (hMe3 hhu).elim (fun h1 ↦ absurd h1.1 (Set.disjoint_right.mp hdisj hh)) fun h2 ↦ ⟨u, h2.2,
        hhu⟩
    have hHC : H.card ≤ C.card := card_le_card_of_injOn
      (fun h ↦ if hh : h ∈ H then (hpair h hh).choose else h)
      (fun h hh ↦ by
        have hm : h ∈ H := hh; simp only [hm, ↓reduceDIte]; exact (hpair h hm).choose_spec.1)
      (fun h₁ hh₁ h₂ hh₂ heq ↦ by
        have h1m : h₁ ∈ H := hh₁; have h2m : h₂ ∈ H := hh₂
        simp only [h1m, h2m, ↓reduceDIte] at heq
        exact hM3.eq_of_adj_right (hpair h₁ h1m).choose_spec.2
          (heq ▸ (hpair h₂ h2m).choose_spec.2))
    omega
  · obtain ⟨h1, h2, h3, -⟩ := MyhillKernelLamport.nemhauserTrotter_triangle_witness
    exact ⟨h1, h2, h3⟩
  · obtain ⟨hFPT, hne, hcne, -⟩ := Computability.inFPT_paramBoolFst_witness
    obtain ⟨hDec, hKer⟩ := inFPT_imp_isTM2Decidable_and_hasComputableKernel hFPT
    exact ⟨⟨(true, 0), hne⟩, ⟨(false, 0), hcne⟩, hFPT, hDec, hKer⟩
  · have hK : (completeGraph (Fin 4)).IsKTree 3 := isKTree_iff.mpr (Or.inl ⟨by simp, rfl⟩)
    refine ⟨SimpleGraph.treewidth_completeGraph_fin 4, hK, ?_, ?_⟩
    · have := hK.two_mul_card_edgeFinset; rw [Fintype.card_fin] at this; omega
    · ext v; rw [MyhillKernelLamport.mem_bussHighDegreeSet]; simp only [mem_univ, iff_true]
      fin_cases v <;> decide

end Computability
