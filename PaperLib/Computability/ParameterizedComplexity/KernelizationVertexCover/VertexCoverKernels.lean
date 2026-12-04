module

public import PaperLib.Computability.ParameterizedComplexity.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.VertexCover

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Graph.Matching.Capacitated
import TauCeti.Combinatorics.Graph.VertexCover.SimpleGraph

/-!
# FPT–Kernelization Equivalence and Classical Vertex-Cover Kernels

Formalizes four pillars of parameterized complexity under standard Lean axioms (1-to-1 with
`VertexCoverKernels.tex`): (1) Downey–Fellows FPT–Kernelization equivalence; (2) Buss's `k² + k`
high-degree vertex-cover kernel; (3) Abu-Khzam–Fellows crown decomposition and `3k` kernel;
(4) Nemhauser–Trotter half-integrality, persistence, and `2k` kernel; and (5) non-vacuity and
sharpness witnesses.
## Main declarations
* `IsFixedParameterTractable`, `IsDecidableParam`, `HasKernelization`,
  `fpt_iff_decidable_hasKernelization`
* `mem_of_isVertexCover_of_lt_degree`, `bussHighDegreeSet`, `bussReducedVerts`,
  `buss_vertexCover_reduction`, `buss_vertexCover_kernel`
* `IsCrownDecomposition`, `crown_vertexCover_reduction`, `crown_vertexCoverNum_eq`,
  `crownDecomposition_lemma`, `crown_vertexCover_3k_kernel`
* `IsFractionalVertexCover`, `nemhauserTrotter_halfIntegral_lpOpt`,
  `nemhauserTrotter_persistence`, `nemhauserTrotter_halfIntegral_vertexCoverKernel`
## Source correspondence
1-to-1 with `VertexCoverKernels.tex` (`kvc-sec:downey-fellows`, `kvc-sec:buss`,
`kvc-sec:crown`, `kvc-sec:nt`, `kvc-sec:witnesses`).
## Formalization notes
None.
-/

public section
namespace Computability.MyhillKernelLamport
open Turing SimpleGraph Finset

/-! ### 1. Downey–Fellows FPT–Kernelization Equivalence -/
section DowneyFellows

/-- A parameterized language `L : ParamLanguage α` is fixed-parameter tractable relative to `ea`
if it belongs to `Computability.InFPTParam ea L`. -/
def IsFixedParameterTractable {α αΓ : Type} (ea : α → List αΓ) (L : ParamLanguage α) : Prop :=
  InFPTParam ea L
/-- Definitional unfolding of `IsFixedParameterTractable`. -/
lemma isFixedParameterTractable_def {α αΓ : Type} (ea : α → List αΓ) (L : ParamLanguage α) :
    IsFixedParameterTractable ea L = InFPTParam ea L := by rfl
/-- Equivalence characterization of `IsFixedParameterTractable`. -/
@[simp, grind =]
lemma isFixedParameterTractable_iff {α αΓ : Type} {ea : α → List αΓ} {L : ParamLanguage α} :
    IsFixedParameterTractable ea L ↔ InFPTParam ea L := by rfl
/-- A parameterized language `L` is decidable relative to `encodeParam ea` if its Boolean
indicator is computed by a multi-stack TM within computable time `T (encodeParam ea p).length`. -/
def IsDecidableParam {α αΓ : Type} (ea : α → List αΓ) (L : ParamLanguage α) : Prop :=
  ∃ (d : α × ℕ → Bool) (T : ℕ → ℕ), (∀ p, p ∈ L ↔ d p = true) ∧ Computable T ∧
    Nonempty (TM2ComputableInParamTime (encodeParam ea) encodeBool
      (fun p ↦ T (encodeParam ea p).length) d)
/-- Definitional unfolding of `IsDecidableParam`. -/
lemma isDecidableParam_def {α αΓ : Type} (ea : α → List αΓ) (L : ParamLanguage α) :
    IsDecidableParam ea L = (∃ (d : α × ℕ → Bool) (T : ℕ → ℕ), (∀ p, p ∈ L ↔ d p = true) ∧
      Computable T ∧ Nonempty (TM2ComputableInParamTime (encodeParam ea) encodeBool
        (fun p ↦ T (encodeParam ea p).length) d)) := by rfl
/-- Equivalence characterization of `IsDecidableParam`. -/
@[simp, grind =]
lemma isDecidableParam_iff {α αΓ : Type} {ea : α → List αΓ} {L : ParamLanguage α} :
    IsDecidableParam ea L ↔ ∃ (d : α × ℕ → Bool) (T : ℕ → ℕ), (∀ p, p ∈ L ↔ d p = true) ∧
      Computable T ∧ Nonempty (TM2ComputableInParamTime (encodeParam ea) encodeBool
        (fun p ↦ T (encodeParam ea p).length) d) := by rfl
/-- A parameterized language `L` admits a kernelization relative to `ea` if there exist a poly-time
map `K` and computable `g` preserving `L`-membership with `|ea (K (x, k)).1| ≤ g k` and
`(K (x, k)).2 ≤ g k`. -/
def HasKernelization {α αΓ : Type} (ea : α → List αΓ) (L : ParamLanguage α) : Prop :=
  ∃ (K : α × ℕ → α × ℕ) (g : ℕ → ℕ),
    ComputableInPolyTime (encodeParam ea) (encodeParam ea) K ∧ Computable g ∧
      (∀ p, p ∈ L ↔ K p ∈ L) ∧ (∀ x k, (ea (K (x, k)).1).length ≤ g k ∧ (K (x, k)).2 ≤ g k)
/-- Definitional unfolding of `HasKernelization`. -/
lemma hasKernelization_def {α αΓ : Type} (ea : α → List αΓ) (L : ParamLanguage α) :
    HasKernelization ea L = (∃ (K : α × ℕ → α × ℕ) (g : ℕ → ℕ),
      ComputableInPolyTime (encodeParam ea) (encodeParam ea) K ∧ Computable g ∧
        (∀ p, p ∈ L ↔ K p ∈ L) ∧
        (∀ x k, (ea (K (x, k)).1).length ≤ g k ∧ (K (x, k)).2 ≤ g k)) := by rfl
/-- Equivalence characterization of `HasKernelization`. -/
@[simp, grind =]
lemma hasKernelization_iff {α αΓ : Type} {ea : α → List αΓ} {L : ParamLanguage α} :
    HasKernelization ea L ↔ ∃ (K : α × ℕ → α × ℕ) (g : ℕ → ℕ),
      ComputableInPolyTime (encodeParam ea) (encodeParam ea) K ∧ Computable g ∧
        (∀ p, p ∈ L ↔ K p ∈ L) ∧
        (∀ x k, (ea (K (x, k)).1).length ≤ g k ∧ (K (x, k)).2 ≤ g k) := by rfl
private lemma length_encodeBinaryNat_le_self (k : ℕ) : (encodeBinaryNat k).length ≤ k := by
  rcases eq_or_ne k 0 with rfl | hk0; · simp
  by_cases h1 : k = 1; · subst h1; simp [encodeBinaryNat_def, Nat.one_bits]
  · have := length_encodeBinaryNat_le k; have := Nat.log_lt_self 2 hk0; omega
private lemma lt_two_pow_length_encodeBinaryNat (k : ℕ) : k < 2 ^ (encodeBinaryNat k).length := by
  induction k using Nat.strong_induction_on with | ind k ih =>
  rcases eq_or_ne k 0 with rfl | hk0; · simp
  rw [encodeBinaryNat_def]; rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · rw [Nat.bit0_bits m (by omega), List.length_cons, pow_succ']; have h := ih m (by omega)
    rw [encodeBinaryNat_def] at h; omega
  · rw [Nat.bit1_bits m, List.length_cons, pow_succ']; have h := ih m (by omega)
    rw [encodeBinaryNat_def] at h; omega
private lemma computable_max_pair : Computable (fun p : ℕ × ℕ ↦ max p.1 p.2) :=
  (Primrec.nat_add.to_comp.comp Computable.fst
    (Primrec.nat_sub.to_comp.comp Computable.snd Computable.fst)).of_eq fun ⟨_, _⟩ ↦ by dsimp; omega
private def prefixMax (f : ℕ → ℕ) : ℕ → ℕ | 0 => f 0 | n + 1 => max (prefixMax f n) (f (n + 1))
private lemma le_prefixMax (f : ℕ → ℕ) {i k : ℕ} (hik : i ≤ k) : f i ≤ prefixMax f k := by
  induction k with
  | zero => obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hik; exact le_rfl
  | succ _ ih =>
    exact (Nat.eq_or_lt_of_le hik).elim (fun h ↦ by subst h; exact le_max_right _ _)
      fun h ↦ (ih (Nat.lt_succ_iff.mp h)).trans (le_max_left _ _)
private lemma computable_prefixMax {f : ℕ → ℕ} (hf : Computable f) : Computable (prefixMax f) := by
  have hstep : Computable₂ (fun (_ : ℕ) (p : ℕ × ℕ) ↦ max p.2 (f (p.1 + 1))) :=
    computable_max_pair.comp (Computable.pair (Computable.snd.comp Computable.snd)
      (hf.comp (Primrec.succ.to_comp.comp (Computable.fst.comp Computable.snd))))
  exact (Computable.nat_rec Computable.id (Computable.const (f 0)) hstep).of_eq fun n ↦ by
    induction n with | zero => rfl | succ n ih => exact congrArg (max · (f (n + 1))) ih
private lemma computable_two_pow : Computable (fun n : ℕ ↦ 2 ^ n) := by
  have hstep : Computable₂ (fun (_ : ℕ) (p : ℕ × ℕ) ↦ 2 * p.2) :=
    Primrec.nat_mul.to_comp.comp (Computable.const 2) (Computable.snd.comp Computable.snd)
  exact (Computable.nat_rec Computable.id (Computable.const 1) hstep).of_eq fun n ↦ by
    induction n with
    | zero => rfl | succ n ih => exact (congrArg (2 * ·) ih).trans (pow_succ' 2 n).symm
private lemma computable_pow_const {f : ℕ → ℕ} (hf : Computable f) :
    ∀ c : ℕ, Computable (fun n ↦ f n ^ c)
  | 0 => by simpa only [pow_zero] using Computable.const 1
  | c + 1 => by
    simpa only [pow_succ] using Primrec.nat_mul.to_comp.comp (computable_pow_const hf c) hf
private lemma poly_eval_le_eval_one_mul_pow (p : Polynomial ℕ) (n : ℕ) :
    p.eval n ≤ p.eval 1 * (n + 1) ^ p.natDegree := by
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum, Polynomial.sum_def, Polynomial.sum_def,
    sum_mul]; refine sum_le_sum fun i hi ↦ ?_; simp only [one_pow, mul_one]
  exact Nat.mul_le_mul_left _ <| (Nat.pow_le_pow_left (Nat.le_succ n) i).trans
    (Nat.pow_le_pow_right (Nat.succ_pos n) (Polynomial.le_natDegree_of_mem_supp i hi))
private lemma cfg_ext {K : Type*} {Γ : K → Type*} {Λ σ : Type*} {c₁ c₂ : TM2.Cfg Γ Λ σ}
    (hl : c₁.l = c₂.l) (hv : c₁.var = c₂.var) (hs : ∀ k, c₁.stk k = c₂.stk k) : c₁ = c₂ := by
  cases c₁; cases c₂; simp only [TM2.Cfg.mk.injEq] at *; exact ⟨hl, hv, funext hs⟩
private lemma iterate_bind_none {σ : Type*} (f : σ → Option σ) : ∀ n, (flip bind f)^[n] none = none
  | 0 => rfl | n + 1 => by rw [Function.iterate_succ_apply]; exact iterate_bind_none f n
private lemma iterate_bind_some_step {σ : Type*} (f : σ → Option σ) (n : ℕ) {c c' : σ}
    (h : f c = some c') : (flip bind f)^[n + 1] (some c) = (flip bind f)^[n] (some c') := by
  rw [Function.iterate_succ_apply]; change (flip bind f)^[n] (f c) = _; rw [h]
private lemma exists_iterate_step {σ : Type*} {f : σ → Option σ} {c c' : σ} {d : Option σ} {m : ℕ}
    (hstep : f c = some c') (h : ∃ s ≤ m, (flip bind f)^[s] (some c') = d) :
    ∃ s ≤ m + 1, (flip bind f)^[s] (some c) = d :=
  let ⟨s, _, hev⟩ := h; ⟨s + 1, by omega, by rw [iterate_bind_some_step f s hstep, hev]⟩
private lemma exists_iterate_trans {σ : Type*} {f : σ → Option σ} {a b : σ} {c : Option σ}
    {m₁ m₂ : ℕ} (h₁ : ∃ s ≤ m₁, (flip bind f)^[s] (some a) = some b)
    (h₂ : ∃ s ≤ m₂, (flip bind f)^[s] (some b) = c) :
    ∃ s ≤ m₁ + m₂, (flip bind f)^[s] (some a) = c :=
  let ⟨s₁, _, hev₁⟩ := h₁; let ⟨s₂, _, hev₂⟩ := h₂
  ⟨s₂ + s₁, by omega, by rw [Function.iterate_add_apply, hev₁, hev₂]⟩
private lemma exists_iterate_while {α σ : Type*} {f : σ → Option σ} {mk : List α → σ} {exit : σ}
    (h0 : f (mk []) = some exit) (h1 : ∀ x xs, f (mk (x :: xs)) = some (mk xs)) :
    ∀ u, ∃ s ≤ u.length + 1, (flip bind f)^[s] (some (mk u)) = some exit
  | [] => ⟨1, le_rfl, h0⟩
  | x :: xs => exists_iterate_step (h1 x xs) (exists_iterate_while h0 h1 xs)
private lemma exists_iterate_rev {α β σ : Type*} {f : σ → Option σ} {mk : List α → List β → σ}
    {g : α → β} (h1 : ∀ x xs acc, f (mk (x :: xs) acc) = some (mk xs (g x :: acc))) :
    ∀ u acc, ∃ s ≤ u.length, (flip bind f)^[s] (some (mk u acc)) =
      some (mk [] ((u.map g).reverse ++ acc))
  | [], _ => ⟨0, le_rfl, rfl⟩
  | x :: xs, acc => by
    rw [List.length_cons, List.map_cons, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    exact exists_iterate_step (h1 x xs acc) (exists_iterate_rev h1 xs (g x :: acc))
private noncomputable def outputsInTimeOfExists (tm : FinTM2) (L : List (tm.Γ tm.k₀))
    (L' : List (tm.Γ tm.k₁)) (t : ℕ) (c₀ c₁ : TM2.Cfg tm.Γ tm.Λ tm.σ)
    (hc₀ : c₀.l = some tm.main ∧ c₀.var = tm.initialState ∧ c₀.stk tm.k₀ = L ∧
      ∀ k, k ≠ tm.k₀ → c₀.stk k = [])
    (hc₁ : c₁.l = none ∧ c₁.var = tm.initialState ∧ c₁.stk tm.k₁ = L' ∧
      ∀ k, k ≠ tm.k₁ → c₁.stk k = [])
    (h : ∃ s ≤ t, (flip bind (TM2.step tm.m))^[s] (some c₀) = some c₁) :
    TM2OutputsInTime tm L (some L') t := by
  let _ := tm.kDecidableEq
  refine ⟨⟨Classical.choose h, ?_⟩, (Classical.choose_spec h).1⟩
  have h₀ : Turing.initList tm L = c₀ := cfg_ext hc₀.1.symm hc₀.2.1.symm fun k ↦ by
    change dite (k = tm.k₀) _ _ = _; by_cases hk : k = tm.k₀ <;>
      [subst hk; skip] <;> simp [hc₀.2.2.1, hc₀.2.2.2, *]
  have h₁ : Turing.haltList tm L' = c₁ := cfg_ext hc₁.1.symm hc₁.2.1.symm fun k ↦ by
    change dite (k = tm.k₁) _ _ = _; by_cases hk : k = tm.k₁ <;>
      [subst hk; skip] <;> simp [hc₁.2.2.1, hc₁.2.2.2, *]
  change (flip bind (TM2.step tm.m))^[Classical.choose h] (some (Turing.initList tm L)) =
    some (Turing.haltList tm L')
  rw [h₀, h₁]; exact (Classical.choose_spec h).2
private abbrev UClockK (KM : Type) := KM ⊕ Fin 4
private abbrev uclockΓ {KM : Type} (ΓM : KM → Type) (Γ₀ Γin : Type) : UClockK KM → Type
  | .inl k => ΓM k | .inr 0 => Γ₀ ⊕ Unit | .inr 1 => Γin | .inr 2 => Unit | .inr 3 => Bool
private abbrev UClockΛ (ΛM : Type) (mK : ℕ) := ΛM ⊕ Fin mK ⊕ Fin 6
private abbrev UClockσ (σM ΛM Γ₀ Γin : Type) :=
  σM × Option ΛM × Option (Γ₀ ⊕ Unit) × Option Γin × Option Bool
section UClock
variable {KM Γ₀ Γin : Type} [DecidableEq KM] {ΓM : KM → Type}
private def uclockMkStk (SM : ∀ k, List (ΓM k)) (s0 : List (Γ₀ ⊕ Unit)) (s1 : List Γin)
    (s2 : List Unit) (s3 : List Bool) : ∀ j, List (uclockΓ ΓM Γ₀ Γin j)
  | .inl k => SM k | .inr 0 => s0 | .inr 1 => s1 | .inr 2 => s2 | .inr 3 => s3
private lemma uclockMkStk_upd_inl (S : ∀ k, List (ΓM k)) a b c d k u :
    Function.update (uclockMkStk (Γ₀ := Γ₀) (Γin := Γin) S a b c d) (.inl k) u =
      uclockMkStk (Function.update S k u) a b c d := funext fun
  | .inl j => by by_cases hj : j = k <;> [subst hj; skip] <;> simp [uclockMkStk, *]
  | .inr j => by fin_cases j <;> rfl
private lemma uclockMkStk_upd0 (S : ∀ k, List (ΓM k)) a b c d u :
    Function.update (uclockMkStk (Γ₀ := Γ₀) (Γin := Γin) S a b c d) (.inr 0) u =
      uclockMkStk S u b c d := funext fun | .inl _ => rfl | .inr j => by fin_cases j <;> rfl
private lemma uclockMkStk_upd1 (S : ∀ k, List (ΓM k)) a b c d u :
    Function.update (uclockMkStk (Γ₀ := Γ₀) (Γin := Γin) S a b c d) (.inr 1) u =
      uclockMkStk S a u c d := funext fun | .inl _ => rfl | .inr j => by fin_cases j <;> rfl
private lemma uclockMkStk_upd2 (S : ∀ k, List (ΓM k)) a b c d u :
    Function.update (uclockMkStk (Γ₀ := Γ₀) (Γin := Γin) S a b c d) (.inr 2) u =
      uclockMkStk S a b u d := funext fun | .inl _ => rfl | .inr j => by fin_cases j <;> rfl
private lemma uclockMkStk_upd3 (S : ∀ k, List (ΓM k)) a b c d u :
    Function.update (uclockMkStk (Γ₀ := Γ₀) (Γin := Γin) S a b c d) (.inr 3) u =
      uclockMkStk S a b c u := funext fun | .inl _ => rfl | .inr j => by fin_cases j <;> rfl
private def liftUClockStmt {ΛM σM : Type} {mK : ℕ} :
    TM2.Stmt ΓM ΛM σM → TM2.Stmt (uclockΓ ΓM Γ₀ Γin) (UClockΛ ΛM mK) (UClockσ σM ΛM Γ₀ Γin)
  | .push k f q => .push (.inl k) (f ∘ (·.1)) (liftUClockStmt q)
  | .peek k f q => .peek (.inl k) (fun s o ↦ (f s.1 o, s.2)) (liftUClockStmt q)
  | .pop k f q => .pop (.inl k) (fun s o ↦ (f s.1 o, s.2)) (liftUClockStmt q)
  | .load a q => .load (fun s ↦ (a s.1, s.2)) (liftUClockStmt q)
  | .branch c q₁ q₂ => .branch (c ∘ (·.1)) (liftUClockStmt q₁) (liftUClockStmt q₂)
  | .goto f => .load (fun s ↦ (s.1, some (f s.1), none, none, none)) (.goto fun _ ↦ .inr (.inr 2))
  | .halt => .goto fun _ ↦ .inr (.inr 3)
private lemma stepAux_liftUClockStmt {ΛM σM : Type} {mK : ℕ} (stmt : TM2.Stmt ΓM ΛM σM)
    (v : σM) (l₀ : ΛM) (S : ∀ k, List (ΓM k)) (r : ℕ) :
    TM2.stepAux (liftUClockStmt (Γ₀ := Γ₀) (Γin := Γin) (mK := mK) stmt)
      (v, some l₀, none, none, none) (uclockMkStk S [] [] (List.replicate r ()) []) =
      let res := TM2.stepAux stmt v S
      match res.l with
      | some l' => ⟨some (.inr (.inr 2)), (res.var, some l', none, none, none),
          uclockMkStk res.stk [] [] (List.replicate r ()) []⟩
      | none => ⟨some (.inr (.inr 3)), (res.var, some l₀, none, none, none),
          uclockMkStk res.stk [] [] (List.replicate r ()) []⟩ := by
  induction stmt generalizing v S with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih =>
    simp only [liftUClockStmt, TM2.stepAux, Function.comp_apply, uclockMkStk, uclockMkStk_upd_inl]
    exact ih _ _
  | branch c _ _ ih₁ ih₂ =>
    simp only [liftUClockStmt, TM2.stepAux, Function.comp_apply]
    cases c v <;> [exact ih₂ _ _; exact ih₁ _ _]
  | goto _ | halt => simp [liftUClockStmt, TM2.stepAux]
end UClock
private noncomputable def clockedDecideCore {α αΓ : Type} [Fintype αΓ]
    (ea : α → List αΓ) (d : α × ℕ → Bool) (T : α × ℕ → ℕ)
    (M : TM2ComputableInParamTime (encodeParam ea) encodeBool T d) :
    TM2ComputableInPolyTime (encodeProdList (encodeParam ea) unaryUnit)
      (id : List Bool → List Bool)
      (fun q : (α × ℕ) × ℕ ↦ if (M.outputsFun q.1).steps ≤ q.2 then [d q.1] else []) := by
  let _ := M.tm.kDecidableEq; let _ := M.tm.kFin; let _ := M.tm.ΛFin; let _ := M.tm.σFin
  let _ := M.tm.Γk₀Fin; let Γ₀ := αΓ ⊕ Bool; let Γin := M.tm.Γ M.tm.k₀
  let mK := Fintype.card M.tm.K; have hmK : 0 < mK := Fintype.card_pos_iff.mpr ⟨M.tm.k₀⟩
  let eK : M.tm.K ≃ Fin mK := Fintype.equivFin M.tm.K
  let dIn : Γin := M.inputAlphabet.invFun (Sum.inr false)
  let σ' := UClockσ M.tm.σ M.tm.Λ Γ₀ Γin; let v₀ : σ' := (M.tm.initialState, none, none, none, none)
  let lblCleanM : Fin mK → UClockΛ M.tm.Λ mK := fun i ↦ .inr (.inl i)
  let lblInit : UClockΛ M.tm.Λ mK := .inr (.inr 0); let lblLoad : UClockΛ M.tm.Λ mK := .inr (.inr 1)
  let lblTick : UClockΛ M.tm.Λ mK := .inr (.inr 2); let lblRead : UClockΛ M.tm.Λ mK := .inr (.inr 3)
  let lblCleanClk : UClockΛ M.tm.Λ mK := .inr (.inr 4)
  let lblFinish : UClockΛ M.tm.Λ mK := .inr (.inr 5); let lblC0 := lblCleanM ⟨0, hmK⟩
  let prog : UClockΛ M.tm.Λ mK → TM2.Stmt (uclockΓ M.tm.Γ Γ₀ Γin) (UClockΛ M.tm.Λ mK) σ' := fun
    | .inl l => liftUClockStmt (M.tm.m l)
    | .inr (.inr 0) => .pop (.inr 0) (fun _ o ↦ (M.tm.initialState, none, o, none, none))
        (.branch (·.2.2.1.isSome)
          (.branch (fun s ↦ match s.2.2.1 with | some (.inl _) => true | _ => false)
            (.push (.inr 1) (fun s ↦ match s.2.2.1 with
                | some (.inl x) => M.inputAlphabet.invFun x | _ => dIn)
              (.load (fun _ ↦ v₀) (.goto fun _ ↦ lblInit)))
            (.push (.inr 2) (fun _ ↦ ()) (.load (fun _ ↦ v₀) (.goto fun _ ↦ lblInit))))
          (.load (fun _ ↦ v₀) (.goto fun _ ↦ lblLoad)))
    | .inr (.inr 1) => .pop (.inr 1) (fun _ o ↦ (M.tm.initialState, none, none, o, none))
        (.branch (·.2.2.2.1.isSome) (.push (.inl M.tm.k₀) (fun s ↦ s.2.2.2.1.getD dIn)
          (.load (fun _ ↦ v₀) (.goto fun _ ↦ lblLoad)))
          (.load (fun _ ↦ (M.tm.initialState, some M.tm.main, none, none, none))
            (.goto fun _ ↦ lblTick)))
    | .inr (.inr 2) => .pop (.inr 2) (fun s o ↦ (s.1, s.2.1, o.map Sum.inr, none, none))
        (.branch (·.2.2.1.isSome) (.load (fun s ↦ (s.1, s.2.1, none, none, none))
          (.goto fun s ↦ match s.2.1 with | some l => Sum.inl l | none => lblRead))
          (.load (fun _ ↦ v₀) (.goto fun _ ↦ lblC0)))
    | .inr (.inr 3) => .pop (.inl M.tm.k₁) (fun _ o ↦
        (M.tm.initialState, none, none, none, o.map M.outputAlphabet)) (.goto fun _ ↦ lblCleanClk)
    | .inr (.inr 4) => .pop (.inr 2) (fun s o ↦
        (M.tm.initialState, none, o.map Sum.inr, none, s.2.2.2.2)) (.branch (·.2.2.1.isSome)
        (.load (fun s ↦ (M.tm.initialState, none, none, none, s.2.2.2.2))
          (.goto fun _ ↦ lblCleanClk))
        (.load (fun s ↦ (M.tm.initialState, none, none, none, s.2.2.2.2))
          (.goto fun _ ↦ lblFinish)))
    | .inr (.inl i) => .pop (.inl (eK.symm i)) (fun _ o ↦
        (M.tm.initialState, none, o.map fun _ ↦ Sum.inr (), none, none)) (.branch (·.2.2.1.isSome)
        (.load (fun _ ↦ v₀) (.goto fun _ ↦ lblCleanM i)) (.load (fun _ ↦ v₀)
          (.goto fun _ ↦ if h : i.1 + 1 < mK then lblCleanM ⟨i.1 + 1, h⟩ else lblFinish)))
    | .inr (.inr 5) => .branch (·.2.2.2.2.isSome)
        (.push (.inr 3) (fun s ↦ s.2.2.2.2.getD false) (.load (fun _ ↦ v₀) .halt))
        (.load (fun _ ↦ v₀) .halt)
  let tm : FinTM2 :=
    { K := UClockK M.tm.K, k₀ := .inr 0, k₁ := .inr 3, Γ := uclockΓ M.tm.Γ Γ₀ Γin,
      Λ := UClockΛ M.tm.Λ mK, main := lblInit, σ := σ', initialState := v₀,
      Γk₀Fin := inferInstanceAs (Fintype (Γ₀ ⊕ Unit)), m := prog }
  let polyTime : Polynomial ℕ :=
    Polynomial.C (5 + mK * (1 + M.tm.stepPushBound)) * Polynomial.X + Polynomial.C (mK + 6)
  refine { tm := tm, inputAlphabet := Equiv.refl _, outputAlphabet := Equiv.refl _,
           time := polyTime, outputsFun := fun ⟨p, b⟩ ↦ ?_ }
  let L := encodeParam ea p; let inM : List Γin := L.map M.inputAlphabet.invFun
  let W := encodeProdList (encodeParam ea) unaryUnit (p, b)
  let outW : List Bool := if (M.outputsFun p).steps ≤ b then [d p] else []
  let st := TM2.step prog; let stM := TM2.step M.tm.m
  let mkStk := uclockMkStk (KM := M.tm.K) (ΓM := M.tm.Γ) (Γ₀ := Γ₀) (Γin := Γin)
  let empM : ∀ k, List (M.tm.Γ k) := fun _ ↦ []; let rep := fun r ↦ List.replicate r ()
  let initM : TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ :=
    ⟨some M.tm.main, M.tm.initialState, Function.update empM M.tm.k₀ inM⟩
  let haltM : TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ :=
    ⟨none, M.tm.initialState, Function.update empM M.tm.k₁ [M.outputAlphabet.invFun (d p)]⟩
  let tickCfg (l : M.tm.Λ) (vM : M.tm.σ) (SM : ∀ j, List (M.tm.Γ j)) (r : ℕ) :
      TM2.Cfg tm.Γ tm.Λ tm.σ :=
    ⟨some lblTick, (vM, some l, none, none, none), mkStk SM [] [] (rep r) []⟩
  change TM2OutputsInTime tm (W.map id) (some (outW.map id)) (polyTime.eval W.length)
  rw [List.map_id, List.map_id]
  have hemp_upd : ∀ k, Function.update empM k [] = empM := fun k ↦ funext fun j ↦ by
    by_cases hj : j = k <;> [subst hj; skip] <;> simp [empM, *]
  have hW_len : W.length = L.length + b := by simp [W, L, length_unaryUnit]
  have hp1 : ∃ s ≤ L.length + b + 1, (flip bind st)^[s] (some ⟨some lblInit, v₀,
      mkStk empM W [] [] []⟩) = some ⟨some lblLoad, v₀, mkStk empM [] inM.reverse (rep b) []⟩ := by
    have ha := exists_iterate_rev (f := st) (mk := fun u acc ↦ ⟨some lblInit, v₀,
        mkStk empM (u.map Sum.inl ++ (rep b).map Sum.inr) acc [] []⟩) (g := M.inputAlphabet.invFun)
      (fun _ _ _ ↦ by simp [st, prog, lblInit, TM2.stepAux, mkStk, uclockMkStk,
        uclockMkStk_upd0, uclockMkStk_upd1, v₀]) L []
    have hb := exists_iterate_rev (f := st) (mk := fun u acc ↦ ⟨some lblInit, v₀,
        mkStk empM (u.map Sum.inr) inM.reverse acc []⟩) (g := fun _ ↦ ()) (fun _ _ _ ↦ by
      simp [st, prog, lblInit, TM2.stepAux, mkStk, uclockMkStk, uclockMkStk_upd0,
        uclockMkStk_upd2, v₀]) (rep b) []
    simp only [List.map_nil, List.nil_append, List.append_nil, List.length_replicate,
      List.map_const', List.reverse_replicate, rep] at ha hb
    rw [show W = L.map Sum.inl ++ (rep b).map Sum.inr by
      simp [W, L, rep, encodeProdList_apply, unaryUnit_def]]
    rcases exists_iterate_trans ha (exists_iterate_trans hb (exists_iterate_step (show st ⟨some
        lblInit, v₀, mkStk empM [] inM.reverse (rep b) []⟩ = some ⟨some lblLoad, v₀,
        mkStk empM [] inM.reverse (rep b) []⟩ by simp [st, prog, lblInit, TM2.stepAux, mkStk,
          uclockMkStk, uclockMkStk_upd0, v₀]) ⟨0, le_rfl, rfl⟩)) with ⟨s, hs, hev⟩
    exact ⟨s, hs.trans (by omega), hev⟩
  have hp2 : ∃ s ≤ L.length + 1, (flip bind st)^[s] (some ⟨some lblLoad, v₀,
      mkStk empM [] inM.reverse (rep b) []⟩) =
      some (tickCfg M.tm.main M.tm.initialState (Function.update empM M.tm.k₀ inM) b) := by
    have hload := exists_iterate_rev (f := st) (mk := fun u acc ↦ ⟨some lblLoad, v₀,
        mkStk (Function.update empM M.tm.k₀ acc) [] u (rep b) []⟩) (g := id) (fun _ _ _ ↦ by
      simp [st, prog, lblLoad, TM2.stepAux, mkStk, uclockMkStk, uclockMkStk_upd1,
        uclockMkStk_upd_inl, v₀]) inM.reverse []
    simp only [List.map_id, List.reverse_reverse, List.append_nil, List.length_reverse,
      List.length_map, hemp_upd, inM] at hload
    exact exists_iterate_trans hload (exists_iterate_step (show st ⟨some lblLoad, v₀,
        mkStk (Function.update empM M.tm.k₀ inM) [] [] (rep b) []⟩ = some (tickCfg M.tm.main
        M.tm.initialState (Function.update empM M.tm.k₀ inM) b) by simp [st, tickCfg, prog,
          lblLoad, TM2.stepAux, mkStk, uclockMkStk, uclockMkStk_upd1, v₀]) ⟨0, le_rfl, rfl⟩)
  have htick_step : ∀ (l : M.tm.Λ) (vM : M.tm.σ) (SM : ∀ k, List (M.tm.Γ k)) (r : ℕ),
      (flip bind st)^[2] (some (tickCfg l vM SM (r + 1))) = let res := TM2.stepAux (M.tm.m l) vM SM
        match res.l with
        | some l' => some (tickCfg l' res.var res.stk r)
        | none => some ⟨some lblRead, (res.var, some l, none, none, none),
            mkStk res.stk [] [] (rep r) []⟩ := fun l vM SM r ↦ by
    rw [iterate_bind_some_step st 1 (show st (tickCfg l vM SM (r + 1)) =
      some ⟨some (Sum.inl l), (vM, some l, none, none, none), mkStk SM [] [] (rep r) []⟩ by
        simp [st, tickCfg, rep, prog, lblTick, TM2.stepAux, mkStk, uclockMkStk, uclockMkStk_upd2]),
      Function.iterate_one]
    change some (TM2.stepAux (prog (Sum.inl l)) _ _) = _
    have hst := stepAux_liftUClockStmt (Γ₀ := Γ₀) (Γin := Γin) (mK := mK) (M.tm.m l) vM l SM r
    dsimp only [prog, tickCfg, rep] at hst ⊢; rw [hst]
    cases (TM2.stepAux (M.tm.m l) vM SM).l <;> rfl
  let houtM := M.outputsFun p; let sM := houtM.steps
  have hinitM_cfg : Turing.initList M.tm inM = initM := cfg_ext rfl rfl fun k ↦ by
    change dite (k = M.tm.k₀) _ _ = _
    by_cases hk : k = M.tm.k₀ <;> [subst hk; skip] <;> simp [initM, empM, *]
  have hhaltM_cfg : Turing.haltList M.tm ((encodeBool (d p)).map M.outputAlphabet.invFun) = haltM :=
    cfg_ext rfl rfl fun k ↦ by
      change dite (k = M.tm.k₁) _ _ = _; by_cases hk : k = M.tm.k₁ <;> [subst hk; skip] <;>
        simp [haltM, encodeBool, empM, *]
  have hM_eval : (flip bind stM)^[sM] (some initM) = some haltM := by
    rw [← hinitM_cfg, ← hhaltM_cfg]; exact houtM.evals_in_steps
  have hrun : ∀ k ≤ b, k < sM → ∃ (l : M.tm.Λ) (vM : M.tm.σ) (SM : ∀ j, List (M.tm.Γ j)),
      (flip bind stM)^[k] (some initM) = some ⟨some l, vM, SM⟩ ∧
        ∃ s ≤ 2 * k, (flip bind st)^[s] (some (tickCfg M.tm.main M.tm.initialState
          (Function.update empM M.tm.k₀ inM) b)) = some (tickCfg l vM SM (b - k)) := fun k ↦ by
    induction k with
    | zero => intro _ _; exact ⟨M.tm.main, M.tm.initialState, _, rfl, 0, le_rfl, rfl⟩
    | succ k ih =>
      intro hkb hks; rcases ih (by omega) (by omega) with ⟨l, vM, SM, hMk, s, hs, hps⟩
      have hMk1 : (flip bind stM)^[k + 1] (some initM) = some (TM2.stepAux (M.tm.m l) vM SM) := by
        rw [Function.iterate_succ_apply', hMk]; rfl
      rcases hcfg : TM2.stepAux (M.tm.m l) vM SM with ⟨_ | l', v', S'⟩
      · have hbad : (flip bind stM)^[sM] (some initM) = none := by
          rw [show sM = ((sM - (k + 2)) + 1) + (k + 1) by omega, Function.iterate_add_apply, hMk1,
            hcfg, Function.iterate_succ_apply]; exact iterate_bind_none _ _
        rw [hbad] at hM_eval; cases hM_eval
      · have h2 := htick_step l vM SM (b - (k + 1)); dsimp only at h2; rw [hcfg] at h2
        refine ⟨l', v', S', by rw [hMk1, hcfg], s + 2, by omega, ?_⟩
        rw [show b - k = (b - (k + 1)) + 1 by omega] at hps
        rw [Nat.add_comm s 2, Function.iterate_add_apply, hps]; exact h2
  have hp34 : ∃ s ≤ 3 * b + mK * (L.length + b * M.tm.stepPushBound + 1) + 4,
      (flip bind st)^[s] (some (tickCfg M.tm.main M.tm.initialState
        (Function.update empM M.tm.k₀ inM) b)) = some ⟨none, v₀, mkStk empM [] [] [] outW⟩ := by
    by_cases hsle : sM ≤ b
    · have hsM_pos : 0 < sM := Nat.pos_of_ne_zero fun h ↦ by simp [h, initM, haltM] at hM_eval
      rcases hrun (sM - 1) (by omega) (by omega) with ⟨lEnd, vM, SM, hMpre, s1, hs1, hps1⟩
      have hMlast : TM2.stepAux (M.tm.m lEnd) vM SM = haltM := by
        have h1 : (flip bind stM)^[sM] (some initM) = some (TM2.stepAux (M.tm.m lEnd) vM SM) := by
          rw [show sM = (sM - 1) + 1 by omega, Function.iterate_succ_apply', hMpre]; rfl
        rw [hM_eval, Option.some.injEq] at h1; exact h1.symm
      have h2 := htick_step lEnd vM SM (b - sM); rw [hMlast] at h2; dsimp only [haltM] at h2
      rw [show b - (sM - 1) = (b - sM) + 1 by omega] at hps1
      let vd : σ' := (M.tm.initialState, none, none, none, some (d p))
      have hread : st ⟨some lblRead, (M.tm.initialState, some lEnd, none, none, none),
          mkStk (Function.update empM M.tm.k₁ [M.outputAlphabet.invFun (d p)]) [] [] (rep (b - sM))
            []⟩ = some ⟨some lblCleanClk, vd, mkStk empM [] [] (rep (b - sM)) []⟩ := by
        change some (TM2.stepAux (prog lblRead) _ _) = _
        simp only [prog, lblRead, TM2.stepAux, mkStk, uclockMkStk, uclockMkStk_upd_inl, vd,
          Function.update_self, Function.update_idem, hemp_upd, List.head?_cons, List.tail_cons,
          Option.map_some]
        rw [show M.outputAlphabet (M.outputAlphabet.invFun (d p)) = d p from
          M.outputAlphabet.right_inv (d p)]
      have hclk := exists_iterate_while (f := st)
        (mk := fun u ↦ ⟨some lblCleanClk, vd, mkStk empM [] [] u []⟩)
        (exit := ⟨some lblFinish, vd, mkStk empM [] [] [] []⟩)
        (by simp [st, prog, lblCleanClk, TM2.stepAux, mkStk, uclockMkStk, uclockMkStk_upd2, vd])
        (fun _ _ ↦ by simp [st, prog, lblCleanClk, TM2.stepAux, mkStk, uclockMkStk,
          uclockMkStk_upd2, vd]) (rep (b - sM))
      rw [show outW = [d p] from ite_eq_left_iff.mpr fun h ↦ absurd hsle h]
      rcases exists_iterate_trans (exists_iterate_trans ⟨s1, hs1, hps1⟩ ⟨2, le_rfl, h2⟩)
        (exists_iterate_step hread (exists_iterate_trans (by simpa [rep] using hclk)
          (exists_iterate_step (show st ⟨some lblFinish, vd, mkStk empM [] [] [] []⟩ =
            some ⟨none, v₀, mkStk empM [] [] [] [d p]⟩ by
              simp [st, prog, lblFinish, TM2.stepAux, mkStk, uclockMkStk, uclockMkStk_upd3, v₀, vd])
            ⟨0, le_rfl, rfl⟩))) with ⟨s, hs, hev⟩
      exact ⟨s, hs.trans (by dsimp only [sM] at hsle ⊢; omega), hev⟩
    · rcases hrun b le_rfl (not_le.mp hsle) with ⟨l, vM, SM, hMb, s1, hs1, hps1⟩
      rw [Nat.sub_self] at hps1
      have hlen_SM : ∀ k, (SM k).length ≤ L.length + b * M.tm.stepPushBound := fun k ↦
        (M.tm.length_iterate_step_stk_le b (c := Turing.initList M.tm inM)
          (c' := ⟨some l, vM, SM⟩) (by rw [hinitM_cfg]; exact hMb) k).trans
          (Nat.add_le_add_right (by
            simp only [Turing.initList]
            by_cases hk : k = M.tm.k₀ <;> [subst hk; skip] <;> simp [inM, *]) _)
      have hcleanM : ∀ (k : ℕ) (i : Fin mK), mK - i.1 = k → ∀ (S : ∀ j, List (M.tm.Γ j)),
          (∀ j : M.tm.K, eK j < i → S j = []) →
          (∀ j, (S j).length ≤ L.length + b * M.tm.stepPushBound) →
          ∃ s ≤ k * (L.length + b * M.tm.stepPushBound + 1), (flip bind st)^[s]
            (some ⟨some (lblCleanM i), v₀, mkStk S [] [] [] []⟩) =
            some ⟨some lblFinish, v₀, mkStk empM [] [] [] []⟩ := fun k ↦ by
        induction k with | zero => intro i hi; omega | succ k ih =>
        intro i hi S hpre hlenS
        have hd := exists_iterate_while (f := st) (mk := fun u ↦ ⟨some (lblCleanM i), v₀,
            mkStk (Function.update S (eK.symm i) u) [] [] [] []⟩)
          (exit := ⟨some (if h : i.1 + 1 < mK then lblCleanM ⟨i.1 + 1, h⟩ else lblFinish),
            v₀, mkStk (Function.update S (eK.symm i) []) [] [] [] []⟩)
          (by simp [st, prog, lblCleanM, TM2.stepAux, mkStk, uclockMkStk, uclockMkStk_upd_inl])
          (fun _ _ ↦ by simp [st, prog, lblCleanM, TM2.stepAux, mkStk, uclockMkStk,
            uclockMkStk_upd_inl]) (S (eK.symm i))
        rw [Function.update_eq_self] at hd; split_ifs at hd with hi1
        · rcases ih ⟨i.1 + 1, hi1⟩ (by dsimp; omega) (Function.update S (eK.symm i) [])
            (fun j hj ↦ by
              by_cases hj1 : j = eK.symm i
              · subst hj1; simp
              · simp only [Function.update_of_ne hj1]; exact hpre j (lt_of_le_of_ne
                  (Nat.lt_succ_iff.mp (Fin.lt_def.mp hj)) fun h ↦ hj1 (eK.eq_symm_apply.mpr h)))
            (fun j ↦ by by_cases hj : j = eK.symm i <;> [subst hj; skip] <;> simp [*]) with
            ⟨s2, hs2, hev2⟩
          rcases exists_iterate_trans hd ⟨s2, hs2, hev2⟩ with ⟨s, hs, hev⟩
          have := hlenS (eK.symm i); exact ⟨s, hs.trans (by rw [Nat.succ_mul]; omega), hev⟩
        · rw [show Function.update S (eK.symm i) [] = empM from funext fun j ↦ by
            by_cases hj : j = eK.symm i
            · subst hj; simp [empM]
            · have : (eK j).1 ≠ i.1 := fun h ↦ hj (eK.eq_symm_apply.mpr (Fin.ext h))
              simp [empM, hj, hpre j (Fin.lt_def.mpr (by have := (eK j).2; omega))]] at hd
          rcases hd with ⟨s, hs, hev⟩; have := hlenS (eK.symm i)
          exact ⟨s, hs.trans (by rw [show k = 0 by omega, Nat.zero_add, Nat.one_mul]; omega), hev⟩
      rw [show outW = [] from ite_eq_right_iff.mpr fun h ↦ absurd h hsle]
      have hto : st (tickCfg l vM SM 0) = some ⟨some lblC0, v₀, mkStk SM [] [] [] []⟩ := by
        simp [st, tickCfg, rep, prog, lblTick, TM2.stepAux, mkStk, uclockMkStk, uclockMkStk_upd2]
      rcases exists_iterate_trans ⟨s1, hs1, hps1⟩ (exists_iterate_step hto
        (exists_iterate_trans (hcleanM mK ⟨0, hmK⟩ (by simp) SM (fun j (hj : eK j < ⟨0, hmK⟩) ↦
            absurd (Fin.lt_def.mp hj) (Nat.not_lt_zero _)) hlen_SM)
          (exists_iterate_step (show st ⟨some lblFinish, v₀, mkStk empM [] [] [] []⟩ =
            some ⟨none, v₀, mkStk empM [] [] [] []⟩ by simp [st, prog, lblFinish, TM2.stepAux, v₀])
            ⟨0, le_rfl, rfl⟩))) with ⟨s, hs, hev⟩
      exact ⟨s, hs.trans (by omega), hev⟩
  refine outputsInTimeOfExists tm W outW (polyTime.eval W.length)
    ⟨some lblInit, v₀, mkStk empM W [] [] []⟩ ⟨none, v₀, mkStk empM [] [] [] outW⟩
    ⟨rfl, rfl, rfl, fun j hj ↦ by
      rcases j with _ | j <;> [rfl; fin_cases j <;> first | exact (hj rfl).elim | rfl]⟩
    ⟨rfl, rfl, rfl, fun j hj ↦ by
      rcases j with _ | j <;> [rfl; fin_cases j <;> first | exact (hj rfl).elim | rfl]⟩ ?_
  rcases exists_iterate_trans (exists_iterate_trans hp1 hp2) hp34 with ⟨s, hs, hev⟩
  refine ⟨s, hs.trans ?_, hev⟩
  simp only [polyTime, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, hW_len]
  have : mK * (L.length + b * M.tm.stepPushBound + 1) ≤
      mK * ((L.length + b) * (1 + M.tm.stepPushBound)) + mK := by
    rw [← mul_add_one]; exact Nat.mul_le_mul_left mK (by nlinarith)
  nlinarith
/-- **Downey–Fellows FPT–Kernelization Equivalence**: over nonempty `α` and finite `αΓ`,
`L : ParamLanguage α` is FPT iff it is decidable (`IsDecidableParam`) and kernelizable
(`HasKernelization`). -/
theorem fpt_iff_decidable_hasKernelization {α αΓ : Type} [Nonempty α] [Finite αΓ]
    {ea : α → List αΓ} {L : ParamLanguage α} :
    IsFixedParameterTractable ea L ↔ IsDecidableParam ea L ∧ HasKernelization ea L := by
  let _ := Fintype.ofFinite αΓ; constructor
  · intro hfpt
    simp only [isFixedParameterTractable_iff, inFPTParam_iff, inFPT_iff,
      computableInFPTTime_iff] at hfpt
    rcases hfpt with ⟨d, hdL, f, c, hf, ⟨M⟩⟩
    refine ⟨⟨d, fun n ↦ prefixMax f (2 ^ n) * (n + 1) ^ c, hdL,
      Primrec.nat_mul.to_comp.comp ((computable_prefixMax hf).comp computable_two_pow)
        (computable_pow_const Primrec.succ.to_comp c), ⟨M.mono fun p ↦ Nat.mul_le_mul_right _
        (le_prefixMax f ((Nat.le_of_lt (lt_two_pow_length_encodeBinaryNat p.2)).trans
          (Nat.pow_le_pow_right (by decide)
            (by rw [length_encodeParam]; exact Nat.le_add_left _ _))))⟩⟩, ?_⟩
    let x₀ : α := Classical.arbitrary α
    by_cases hL_emp : ∀ p, p ∉ L
    · exact ⟨fun _ ↦ (x₀, 0), fun _ ↦ (ea x₀).length, computableInPolyTime_const _ _ (x₀, 0),
        Computable.const _, fun p ↦ ⟨fun h ↦ (hL_emp p h).elim, fun h ↦ (hL_emp _ h).elim⟩,
        fun _ _ ↦ ⟨le_rfl, Nat.zero_le _⟩⟩
    by_cases hL_univ : ∀ p, p ∈ L
    · exact ⟨fun _ ↦ (x₀, 0), fun _ ↦ (ea x₀).length, computableInPolyTime_const _ _ (x₀, 0),
        Computable.const _, fun _ ↦ ⟨fun _ ↦ hL_univ _, fun _ ↦ hL_univ _⟩,
        fun _ _ ↦ ⟨le_rfl, Nat.zero_le _⟩⟩
    push Not at hL_emp hL_univ; rcases hL_emp with ⟨y₀, hy₀⟩; rcases hL_univ with ⟨n₀, hn₀⟩
    let out : α × ℕ → List Bool := fun p ↦
      if (M.outputsFun p).steps ≤ ((encodeParam ea p).length + 1) ^ (c + 1) then [d p] else []
    have hout : ComputableInPolyTime (encodeParam ea) (id : List Bool → List Bool) out :=
      (((computableInPolyTime_id (encodeParam ea)).prodMk
        (computableInPolyTime_evalPoly_unary (encodeParam ea) ((Polynomial.X + 1) ^ (c + 1)))).comp
        (computableInPolyTime_iff.mpr ⟨clockedDecideCore ea d _ M⟩)).of_eq
        fun p ↦ by dsimp only [Function.comp_apply, out]; simp
    have hne : ComputableInPolyTime (encodeParam ea) encodeBool
        (fun p ↦ decide (0 < (out p).length)) :=
      ((computableInPolyTime_const (encodeParam ea) unaryUnit 0).prodMk
        (hout.comp (computableInPolyTime_length (id : List Bool → List Bool)))).comp
        computableInPolyTime_lt_unary
    let K : α × ℕ → α × ℕ := fun p ↦
      if decide (0 < (out p).length) then (if (out p).headD false then y₀ else n₀) else p
    let g : ℕ → ℕ := fun k ↦
      max (max (ea y₀.1).length (ea n₀.1).length) (max (max y₀.2 n₀.2) (max (f k) k))
    have hKp : ∀ p, K p = if (M.outputsFun p).steps ≤ ((encodeParam ea p).length + 1) ^ (c + 1)
        then (if d p then y₀ else n₀) else p := fun p ↦ by
      dsimp only [K, out]
      by_cases hs : (M.outputsFun p).steps ≤ ((encodeParam ea p).length + 1) ^ (c + 1) <;>
        · simp only [hs, ↓reduceIte]; simp
    refine ⟨K, g, ComputableInPolyTime.ite hne (ComputableInPolyTime.ite
        (hout.comp computableInPolyTime_list_headD) (computableInPolyTime_const _ _ y₀)
        (computableInPolyTime_const _ _ n₀)) (computableInPolyTime_id (encodeParam ea)),
      computable_max_pair.comp (Computable.pair (Computable.const _)
        (computable_max_pair.comp (Computable.pair (Computable.const _)
          (computable_max_pair.comp (Computable.pair hf Computable.id))))), ?_, ?_⟩
    · intro p; rw [hKp]; split_ifs with _ hd
      · exact ⟨fun _ ↦ hy₀, fun _ ↦ (hdL p).mpr hd⟩
      · exact ⟨fun hp ↦ absurd ((hdL p).mp hp) hd, fun h ↦ absurd h hn₀⟩
      · rfl
    · intro x k; rw [hKp]; split_ifs with hsle
      · exact ⟨by dsimp [g]; omega, by dsimp [g]; omega⟩
      · exact ⟨by dsimp [g]; omega, by dsimp [g]; omega⟩
      · have hlt : ((encodeParam ea (x, k)).length + 1) ^ (c + 1) <
            f k * ((encodeParam ea (x, k)).length + 1) ^ c :=
          (Nat.lt_of_not_le hsle).trans_le (M.outputsFun (x, k)).steps_le_m
        rw [pow_succ'] at hlt; have := Nat.lt_of_mul_lt_mul_right hlt
        have : (ea x).length ≤ (encodeParam ea (x, k)).length := by
          rw [length_encodeParam]; exact Nat.le_add_right _ _
        dsimp only [g]; constructor <;> omega
  · rintro ⟨⟨d, T, hdL, hT, ⟨Md⟩⟩, ⟨K, g, hK_poly, hg, hK_mem, hK_size⟩⟩
    rcases computableInPolyTime_iff.mp hK_poly with ⟨MK⟩
    let c := MK.time.natDegree
    let B : ℕ → ℕ := fun k ↦ MK.time.eval 1 + 4 * g k + 2 + prefixMax T (2 * g k)
    simp only [isFixedParameterTractable_iff, inFPTParam_iff, inFPT_iff, computableInFPTTime_iff]
    refine ⟨d ∘ K, fun p ↦ (hK_mem p).trans (hdL (K p)), B, c,
      Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp
        (Primrec.nat_add.to_comp.comp (Computable.const _)
          (Primrec.nat_mul.to_comp.comp (Computable.const 4) hg)) (Computable.const 2))
        ((computable_prefixMax hT).comp (Primrec.nat_mul.to_comp.comp (Computable.const 2) hg)),
      ⟨((TM2ComputableInParamTime.of_polyTime MK).comp Md).mono fun ⟨x, k⟩ ↦ ?_⟩⟩
    set n := (encodeParam ea (x, k)).length
    have hK_len : (encodeParam ea (K (x, k))).length ≤ 2 * g k := by
      rw [length_encodeParam]; have := (hK_size x k).1
      have := (length_encodeBinaryNat_le_self (K (x, k)).2).trans (hK_size x k).2; omega
    have := poly_eval_le_eval_one_mul_pow MK.time n
    have hpow : 1 ≤ (n + 1) ^ c := Nat.one_le_pow c (n + 1) (Nat.succ_pos n)
    have : 2 * (encodeParam ea (K (x, k))).length ≤ 4 * g k * (n + 1) ^ c :=
      (by omega : 2 * (encodeParam ea (K (x, k))).length ≤ 4 * g k).trans
        (by simpa using Nat.mul_le_mul_left (4 * g k) hpow)
    have : T (encodeParam ea (K (x, k))).length ≤ prefixMax T (2 * g k) * (n + 1) ^ c :=
      (le_prefixMax T hK_len).trans (by simpa using Nat.mul_le_mul_left _ hpow)
    dsimp [B]; nlinarith
end DowneyFellows
/-! ### 2. Buss's `k² + k` High-Degree Vertex-Cover Kernel -/
section BussKernel
/-- Any vertex of degree strictly greater than `k` belongs to every `k`-vertex cover. -/
theorem mem_of_isVertexCover_of_lt_degree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} {k : ℕ} (hS : G.IsVertexCover (S : Set V))
    (hcard : #S ≤ k) {v : V} (hdeg : k < G.degree v) : v ∈ S := by
  by_contra hv
  have := (G.card_neighborFinset_eq_degree v).symm.trans_le ((card_le_card fun w hw ↦
    (hS ((G.mem_neighborFinset v w).mp hw)).resolve_left hv).trans hcard); omega
/-- The set of high-degree vertices `{v | k < G.degree v}` forced into every `k`-vertex cover. -/
def bussHighDegreeSet {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) : Finset V := univ.filter fun v ↦ k < G.degree v
/-- Definitional unfolding of `bussHighDegreeSet`. -/
lemma bussHighDegreeSet_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) : bussHighDegreeSet G k = univ.filter fun v ↦ k < G.degree v := by rfl
/-- Membership characterization for `bussHighDegreeSet`. -/
@[simp, grind =]
lemma mem_bussHighDegreeSet {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} {v : V} : v ∈ bussHighDegreeSet G k ↔ k < G.degree v := by simp [bussHighDegreeSet_def]
/-- The reduced vertex set of Buss's kernel: non-high-degree vertices with a low-degree neighbor. -/
def bussReducedVerts {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) : Finset V :=
  univ.filter fun v ↦ G.degree v ≤ k ∧ 0 < #((G.neighborFinset v).filter fun w ↦ G.degree w ≤ k)
/-- Definitional unfolding of `bussReducedVerts`. -/
lemma bussReducedVerts_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) : bussReducedVerts G k = univ.filter fun v ↦
      G.degree v ≤ k ∧ 0 < #((G.neighborFinset v).filter fun w ↦ G.degree w ≤ k) := by rfl
/-- Membership characterization for `bussReducedVerts`. -/
@[simp, grind =]
lemma mem_bussReducedVerts {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} {v : V} :
    v ∈ bussReducedVerts G k ↔ G.degree v ≤ k ∧ ∃ w, G.degree w ≤ k ∧ G.Adj v w := by
  simp only [bussReducedVerts_def, mem_filter, mem_univ, true_and, card_pos, Finset.Nonempty,
    G.mem_neighborFinset]
  exact and_congr_right fun _ ↦ ⟨fun ⟨w, h⟩ ↦ ⟨w, h.2, h.1⟩, fun ⟨w, h1, h2⟩ ↦ ⟨w, h2, h1⟩⟩
/-- **Buss's Reduction Rule**: `G` has a `k`-vertex cover iff `|H| ≤ k` and the induced graph on
`bussReducedVerts G k` has a `(k - |H|)`-vertex cover, where `H = bussHighDegreeSet G k`. -/
theorem buss_vertexCover_reduction {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    (∃ S : Finset V, G.IsVertexCover (S : Set V) ∧ #S ≤ k) ↔
      #(bussHighDegreeSet G k) ≤ k ∧
        ∃ S' : Finset (bussReducedVerts G k),
          (G.induce (bussReducedVerts G k : Set V)).IsVertexCover (S' : Set _) ∧
            #S' ≤ k - #(bussHighDegreeSet G k) := by
  classical
  set H := bussHighDegreeSet G k; set R := bussReducedVerts G k; constructor
  · rintro ⟨S, hS, hcard⟩
    have hHS : H ⊆ S := fun _ hv ↦
      mem_of_isVertexCover_of_lt_degree hS hcard (mem_bussHighDegreeSet.mp hv)
    refine ⟨(card_le_card hHS).trans hcard, univ.filter (·.1 ∈ S),
      fun u v huv ↦ by rcases hS huv with h | h <;> [left; right] <;> simpa using h, ?_⟩
    have hle : #(univ.filter fun v : R ↦ v.1 ∈ S) ≤ #(S \ H) :=
      card_le_card_of_injOn Subtype.val (fun v hv ↦ mem_sdiff.mpr
        ⟨(mem_filter.mp hv).2, by simpa [H] using (mem_bussReducedVerts.mp v.2).1⟩)
        Subtype.val_injective.injOn
    rw [card_sdiff_of_subset hHS] at hle; exact hle.trans (Nat.sub_le_sub_right hcard #H)
  · rintro ⟨_, S', hS', hS'card⟩
    refine ⟨H ∪ S'.image Subtype.val, fun {u v} huv ↦ ?_,
      (card_union_le ..).trans (by have := card_image_le (s := S') (f := Subtype.val); omega)⟩
    by_cases hu : u ∈ H; · exact Or.inl (mem_union_left _ hu)
    by_cases hv : v ∈ H; · exact Or.inr (mem_union_left _ hv)
    have hnr : ∀ w, w ∉ H → G.degree w ≤ k := fun w hw ↦ not_lt.mp (by simpa [H] using hw)
    rcases hS' (show (G.induce (R : Set V)).Adj ⟨u, mem_bussReducedVerts.mpr ⟨hnr u hu, v,
      hnr v hv, huv⟩⟩ ⟨v, mem_bussReducedVerts.mpr ⟨hnr v hv, u, hnr u hu, huv.symm⟩⟩ from huv)
      with h | h <;> [left; right] <;> exact mem_union_right _ (mem_image_of_mem _ h)
/-- **Buss's `k² + k` Vertex-Cover Kernel**: on yes-instances, `|H| ≤ k` and `G'` satisfies
`|E(G')| ≤ (k - |H|) * k ≤ k ^ 2` and `|R| ≤ (k - |H|) * (k + 1) ≤ k ^ 2 + k`. -/
theorem buss_vertexCover_kernel {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (h : ∃ S : Finset V, G.IsVertexCover (S : Set V) ∧ #S ≤ k) :
    let H := bussHighDegreeSet G k; let R := bussReducedVerts G k
    #H ≤ k ∧ #(G.induce (R : Set V)).edgeFinset ≤ (k - #H) * k ∧
      #(G.induce (R : Set V)).edgeFinset ≤ k ^ 2 ∧ #R ≤ (k - #H) * (k + 1) ∧ #R ≤ k ^ 2 + k := by
  classical
  set H := bussHighDegreeSet G k; set R := bussReducedVerts G k; set G' := G.induce (R : Set V)
  rcases (buss_vertexCover_reduction G k).mp h with ⟨hHle, S', hS', hS'card⟩
  have hdeg : ∀ v : R, G'.degree v ≤ k := fun v ↦ by
    rw [← G'.card_neighborFinset_eq_degree]
    exact (card_le_card_of_injOn Subtype.val (fun _ hw ↦ (G.mem_neighborFinset _ _).mpr
      ((G'.mem_neighborFinset _ _).mp hw)) Subtype.val_injective.injOn).trans
      ((G.card_neighborFinset_eq_degree v.1).symm ▸ (mem_bussReducedVerts.mp v.2).1)
  have hsum : ∑ v ∈ S', G'.degree v ≤ #S' * k :=
    (sum_le_sum fun v _ ↦ hdeg v).trans (by rw [sum_const, smul_eq_mul])
  have hE_le : #G'.edgeFinset ≤ (k - #H) * k := (card_le_card
    (t := S'.biUnion fun v ↦ G'.incidenceFinset v) fun e he ↦ by
      induction e using Sym2.ind with | h u v =>
      have hadj := G'.mem_edgeFinset.mp he
      rcases hS' hadj with hu | hv <;> exact mem_biUnion.mpr
        ⟨_, ‹_›, G'.mem_incidenceFinset.mpr ⟨G'.mem_edgeSet.mpr hadj, by simp⟩⟩).trans
    (card_biUnion_le.trans ((by simpa only [G'.card_incidenceFinset_eq_degree] using hsum :
      ∑ v ∈ S', #(G'.incidenceFinset v) ≤ #S' * k).trans (Nat.mul_le_mul_right k hS'card)))
  have hV_le : #R ≤ (k - #H) * (k + 1) := by
    have hsub : (univ : Finset R) ⊆ S' ∪ S'.biUnion fun v ↦ G'.neighborFinset v := fun u _ ↦ by
      rcases (mem_bussReducedVerts.mp u.2).2 with ⟨w, hwd, huw⟩
      have hwR : w ∈ R := mem_bussReducedVerts.mpr
        ⟨hwd, u.1, (mem_bussReducedVerts.mp u.2).1, huw.symm⟩
      rcases hS' (show G'.Adj u ⟨w, hwR⟩ from huw) with hu | hw
      · exact mem_union_left _ hu
      · exact mem_union_right _
          (mem_biUnion.mpr ⟨⟨w, hwR⟩, hw, (G'.mem_neighborFinset _ _).mpr huw.symm⟩)
    rw [← Fintype.card_coe R, ← card_univ]
    have := (card_le_card hsub).trans (card_union_le _ _)
    have : ∑ v ∈ S', #(G'.neighborFinset v) ≤ #S' * k := by
      simpa only [G'.card_neighborFinset_eq_degree] using hsum
    have := card_biUnion_le (s := S') (t := fun v ↦ G'.neighborFinset v)
    exact (by nlinarith : #(univ : Finset R) ≤ #S' * (k + 1)).trans
      (Nat.mul_le_mul_right (k + 1) hS'card)
  exact ⟨hHle, hE_le, hE_le.trans (by simpa [sq] using Nat.mul_le_mul_right k (Nat.sub_le k #H)),
    hV_le, hV_le.trans ((Nat.mul_le_mul_right (k + 1) (Nat.sub_le k #H)).trans (by nlinarith))⟩
end BussKernel
/-! ### 3. Abu-Khzam–Fellows Crown Decomposition Lemma and `3k` Vertex-Cover Kernel -/
section CrownKernel
private lemma matching_verts_le_two_mul_edges {V : Type*} [Fintype V] {G : SimpleGraph V}
    {M : G.Subgraph} (hM : M.IsMatching) :
    let _ := Classical.decPred (· ∈ M.verts); let _ := Classical.decPred (· ∈ M.edgeSet)
    #M.verts.toFinset ≤ 2 * #M.edgeSet.toFinset := by
  classical
  let f : Sym2 V × Bool → V := fun p ↦ if p.2 then p.1.out.1 else p.1.out.2
  have hsub : M.verts.toFinset ⊆ (M.edgeSet.toFinset ×ˢ (univ : Finset Bool)).image f := by
    intro v hv; rcases hM (Set.mem_toFinset.mp hv) with ⟨w, hvw, _⟩
    have hmem : v ∈ (s(v, w) : Sym2 V) := Sym2.mem_mk_left v w
    rw [← Quot.out_eq (s(v, w) : Sym2 V), Sym2.mem_iff] at hmem
    rcases hmem with h | h
    · exact mem_image.mpr ⟨(s(v, w), true),
        mem_product.mpr ⟨Set.mem_toFinset.mpr hvw, mem_univ _⟩, by dsimp only [f]; exact h.symm⟩
    · exact mem_image.mpr ⟨(s(v, w), false),
        mem_product.mpr ⟨Set.mem_toFinset.mpr hvw, mem_univ _⟩, by dsimp only [f]; exact h.symm⟩
  exact (card_le_card hsub).trans (card_image_le.trans (by simp [card_product, mul_comm]))
private lemma matching_edges_le_cover {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : G.Subgraph} (hM : M.IsMatching) {T : Finset V}
    (hTM : (T : Set V) ⊆ M.verts) (hTcov : ∀ a b, M.Adj a b → a ∈ T ∨ b ∈ T) :
    M.edgeSet.ncard ≤ #T := by
  classical
  let _ := Fintype.ofFinite V
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, ← Fintype.card_coe T]
  refine Fintype.card_le_of_surjective (fun z : T ↦ hM.toEdge ⟨z.1, hTM z.2⟩) fun ⟨e, he⟩ ↦ ?_
  induction e using Sym2.ind with | h a b =>
    have hab := Subgraph.mem_edgeSet.mp he
    exact (hTcov a b hab).elim (fun ha ↦ ⟨⟨a, ha⟩, hM.toEdge_eq_of_adj hab⟩) fun hb ↦
      ⟨⟨b, hb⟩, by simpa [Sym2.eq_swap] using hM.toEdge_eq_of_adj hab.symm⟩
private lemma matching_edges_le_vc {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : G.Subgraph} (hM : M.IsMatching) {S : Finset V} (hS : G.IsVertexCover (S : Set V)) :
    M.edgeSet.ncard ≤ #S := by
  classical
  let _ := Fintype.ofFinite V
  exact (matching_edges_le_cover hM (fun _ hx ↦ Set.mem_toFinset.mp (mem_inter.mp hx).2)
    fun _ _ hab ↦ (hS (M.adj_sub hab)).elim
      (fun ha ↦ Or.inl (mem_inter.mpr ⟨ha, Set.mem_toFinset.mpr hab.fst_mem⟩))
      (fun hb ↦ Or.inr (mem_inter.mpr ⟨hb, Set.mem_toFinset.mpr hab.snd_mem⟩))).trans
    (card_le_card inter_subset_left)
private lemma konig_bipartiteWith {V : Type*} [Finite V] {G : SimpleGraph V} {s t : Set V}
    (h : G.IsBipartiteWith s t) :
    ∃ (M : G.Subgraph) (S : Finset V),
      M.IsMatching ∧ G.IsVertexCover (S : Set V) ∧ M.edgeSet.ncard = #S := by
  classical
  let _ := Fintype.ofFinite V; let Γ := Graph.ofSimpleGraph G
  have : Fintype Γ.vertexSet := Fintype.ofFinite _; have : Fintype Γ.edgeSet := Fintype.ofFinite _
  let L : Finset Γ.vertexSet := univ.filter fun v ↦ v.1 ∈ tᶜ
  let R : Finset Γ.vertexSet := univ.filter fun v ↦ v.1 ∈ t
  have hLR : Γ.IsBipartition L R := by
    rw [isBipartition_ofSimpleGraph_iff,
      show Subtype.val '' (L : Set Γ.vertexSet) = tᶜ by ext x; simp [L, Γ],
      show Subtype.val '' (R : Set Γ.vertexSet) = t by ext x; simp [R, Γ], Set.compl_union_self]
    exact ⟨⟨disjoint_compl_left, fun {u v} huv ↦ (h.mem_of_adj huv).imp
      (fun ⟨hu, hv⟩ ↦ ⟨Set.disjoint_left.mp h.disjoint hu, hv⟩)
      (fun ⟨hu, hv⟩ ↦ ⟨hu, Set.disjoint_left.mp h.disjoint hv⟩)⟩, rfl⟩
  obtain ⟨x, C, hx, hC, hsum⟩ := hLR.exists_isCapacitatedMatching_isVertexCover_sum_eq (fun _ ↦ 1)
  have hloopless : Γ.Loopless := hLR.loopless; have hxM := hx.isMatching
  let E₀ : Set (Sym2 V) := Subtype.val '' {e : Γ.edgeSet | x e ≠ 0}
  have hsub : E₀ ⊆ G.edgeSet := by rintro e ⟨e', -, rfl⟩; simpa [Γ] using e'.2
  have hdisj : ∀ ⦃e₁⦄, e₁ ∈ E₀ → ∀ ⦃e₂⦄, e₂ ∈ E₀ → ∀ ⦃v : V⦄, v ∈ e₁ → v ∈ e₂ → e₁ = e₂ := by
    rintro _ ⟨e₁, he₁, rfl⟩ _ ⟨e₂, he₂, rfl⟩ v hv₁ hv₂
    exact congrArg Subtype.val (hxM.eq_of_inc he₁ he₂
      ((Graph.ofSimpleGraph_isLink ..).mpr
        ⟨(Sym2.other_spec hv₁).symm, by simpa [Γ] using e₁.2⟩).inc_left
      ((Graph.ofSimpleGraph_isLink ..).mpr
        ⟨(Sym2.other_spec hv₂).symm, by simpa [Γ] using e₂.2⟩).inc_left)
  let M : G.Subgraph :=
    { verts := {v : V | ∃ e ∈ E₀, v ∈ e}, Adj := fun u v ↦ s(u, v) ∈ E₀
      adj_sub := fun {u v} h ↦ hsub h, edge_vert := fun {u v} h ↦ ⟨s(u, v), h, Sym2.mem_mk_left u v⟩
      symm.symm := fun _ _ h ↦ by simpa [Sym2.eq_swap] using h }
  have hM : M.IsMatching := fun v ⟨e, he, hve⟩ ↦
    ⟨Sym2.Mem.other hve, by change s(v, Sym2.Mem.other hve) ∈ E₀; rwa [Sym2.other_spec hve],
      fun w hw ↦ by
        have he1 : s(v, Sym2.Mem.other hve) ∈ E₀ := by rwa [Sym2.other_spec hve]
        rcases Sym2.eq_iff.mp (hdisj hw he1 (Sym2.mem_mk_left v w) (Sym2.mem_mk_left v _)) with
          ⟨_, hww⟩ | ⟨_, hwv⟩
        · exact hww
        · exact absurd hwv.symm (G.ne_of_adj (G.mem_edgeSet.mp (hsub hw)))⟩
  have hMe : M.edgeSet = E₀ := by ext e; induction e using Sym2.ind with | _ u v => rfl
  refine ⟨M, C.image Subtype.val, hM,
    by rw [coe_image, isVertexCover_ofSimpleGraph_image_iff]; exact hC, ?_⟩
  rw [hMe, Set.ncard_image_of_injective _ Subtype.val_injective,
    show ({e : Γ.edgeSet | x e ≠ 0} : Set Γ.edgeSet) =
      ((univ.filter fun e : Γ.edgeSet ↦ x e ≠ 0 : Finset Γ.edgeSet) : Set Γ.edgeSet) by
        ext e; simp, Set.ncard_coe_finset, ← hx.sum_eq_card_support, hsum]
  simp [card_image_of_injective C Subtype.val_injective]
/-- A **crown decomposition** `(C, H)` of `G` consists of nonempty disjoint sets `C` and `H` where
`C` is independent, `N(C) ⊆ H`, and a matching `M` in `G` between `C` and `H` saturates `H`. -/
def IsCrownDecomposition {V : Type*} (G : SimpleGraph V) (C H : Set V) : Prop :=
  C.Nonempty ∧ H.Nonempty ∧ Disjoint C H ∧ G.IsIndepSet C ∧ (∀ c ∈ C, ∀ v, G.Adj c v → v ∈ H) ∧
    ∃ M : G.Subgraph, M.IsMatching ∧ H ⊆ M.verts ∧
      ∀ ⦃u v⦄, M.Adj u v → (u ∈ C ∧ v ∈ H) ∨ (u ∈ H ∧ v ∈ C)
/-- Definitional unfolding of `IsCrownDecomposition`. -/
lemma isCrownDecomposition_def {V : Type*} (G : SimpleGraph V) (C H : Set V) :
    IsCrownDecomposition G C H = (C.Nonempty ∧ H.Nonempty ∧ Disjoint C H ∧ G.IsIndepSet C ∧
      (∀ c ∈ C, ∀ v, G.Adj c v → v ∈ H) ∧ ∃ M : G.Subgraph, M.IsMatching ∧ H ⊆ M.verts ∧
        ∀ ⦃u v⦄, M.Adj u v → (u ∈ C ∧ v ∈ H) ∨ (u ∈ H ∧ v ∈ C)) := by rfl
/-- Equivalence characterization of `IsCrownDecomposition`. -/
@[simp, grind =]
lemma isCrownDecomposition_iff {V : Type*} {G : SimpleGraph V} {C H : Set V} :
    IsCrownDecomposition G C H ↔ C.Nonempty ∧ H.Nonempty ∧ Disjoint C H ∧ G.IsIndepSet C ∧
      (∀ c ∈ C, ∀ v, G.Adj c v → v ∈ H) ∧ ∃ M : G.Subgraph, M.IsMatching ∧ H ⊆ M.verts ∧
        ∀ ⦃u v⦄, M.Adj u v → (u ∈ C ∧ v ∈ H) ∨ (u ∈ H ∧ v ∈ C) := by rfl
/-- **Crown Reduction Rule**: if `(C, H)` is a crown decomposition of `G`, then `G` admits a
`k`-vertex cover iff `|H| ≤ k` and `G \ (C ∪ H)` admits a `(k - |H|)`-vertex cover. -/
theorem crown_vertexCover_reduction {V : Type*} (G : SimpleGraph V) {C H : Finset V}
    (hcrown : IsCrownDecomposition G (C : Set V) (H : Set V)) (k : ℕ) :
    (∃ S : Finset V, G.IsVertexCover (S : Set V) ∧ #S ≤ k) ↔
      #H ≤ k ∧ ∃ S' : Finset {v : V | v ∉ C ∧ v ∉ H},
        (G.induce {v : V | v ∉ C ∧ v ∉ H}).IsVertexCover (S' : Set _) ∧ #S' ≤ k - #H := by
  classical
  rcases hcrown with ⟨_, _, hdisj, _, hNC, M, hM, hHM, hMe⟩
  have hdisjHC := disjoint_left.mp (disjoint_coe.mp hdisj.symm); constructor
  · rintro ⟨S, hS, hcard⟩
    have hpair : ∀ h ∈ H, ∃ c ∈ C, M.Adj h c := fun h hh ↦ let ⟨c, hhc, _⟩ := hM (hHM hh)
      (hMe hhc).elim (fun h1 ↦ absurd h1.1 (hdisjHC hh)) fun h2 ↦ ⟨c, h2.2, hhc⟩
    let φ : V → V := fun h ↦ if h ∈ S then h else if hh : h ∈ H then (hpair h hh).choose else h
    have hH_le : #H ≤ #(S ∩ (C ∪ H)) := card_le_card_of_injOn φ
      (fun h hh ↦ by
        have hm : h ∈ H := hh; dsimp only [φ]; split_ifs with hs
        · exact mem_inter.mpr ⟨hs, mem_union_right _ hm⟩
        · have hs' := (hpair h hm).choose_spec
          exact mem_inter.mpr ⟨(hS (M.adj_sub hs'.2)).resolve_left hs, mem_union_left _ hs'.1⟩)
      (fun h₁ hh₁ h₂ hh₂ heq ↦ by
        have h1m : h₁ ∈ H := hh₁; have h2m : h₂ ∈ H := hh₂; dsimp only [φ] at heq
        split_ifs at heq with h1 h2
        · exact heq
        · exact absurd (heq ▸ (hpair h₂ h2m).choose_spec.1) (hdisjHC h1m)
        · exact absurd (heq.symm ▸ (hpair h₁ h1m).choose_spec.1) (hdisjHC h2m)
        · exact hM.eq_of_adj_right (hpair h₁ h1m).choose_spec.2
            (heq ▸ (hpair h₂ h2m).choose_spec.2))
    let S' : Finset {v : V | v ∉ C ∧ v ∉ H} := S.subtype fun v ↦ v ∉ C ∧ v ∉ H
    refine ⟨hH_le.trans ((card_le_card inter_subset_left).trans hcard), S',
      fun _ _ huv ↦ (hS huv).elim (fun h ↦ Or.inl (mem_subtype.mpr h))
        (fun h ↦ Or.inr (mem_subtype.mpr h)), ?_⟩
    have : #S' ≤ #(S \ (C ∪ H)) := card_le_card_of_injOn Subtype.val
      (fun v hv ↦ mem_sdiff.mpr ⟨mem_subtype.mp hv, fun h ↦
        (mem_union.mp h).elim v.2.1 v.2.2⟩) Subtype.val_injective.injOn
    have := card_sdiff_add_card_inter S (C ∪ H); omega
  · rintro ⟨_, S', hS', hS'card⟩
    refine ⟨H ∪ S'.image Subtype.val, fun {u v} huv ↦ ?_,
      (card_union_le ..).trans (by have := card_image_le (s := S') (f := Subtype.val); omega)⟩
    by_cases huH : u ∈ H; · exact Or.inl (mem_union_left _ huH)
    by_cases hvH : v ∈ H; · exact Or.inr (mem_union_left _ hvH)
    by_cases huC : u ∈ C; · exact Or.inr (mem_union_left _ (hNC u huC v huv))
    by_cases hvC : v ∈ C; · exact Or.inl (mem_union_left _ (hNC v hvC u huv.symm))
    rcases hS' (show (G.induce {x : V | x ∉ C ∧ x ∉ H}).Adj ⟨u, huC, huH⟩
      ⟨v, hvC, hvH⟩ from huv) with h | h <;> [left; right] <;>
      exact mem_union_right _ (mem_image_of_mem _ h)
private lemma exists_vc_iff_vertexCoverNum_le {V : Type*} [Finite V] (G : SimpleGraph V) (k : ℕ) :
    (∃ S : Finset V, G.IsVertexCover (S : Set V) ∧ #S ≤ k) ↔ G.vertexCoverNum ≤ (k : ℕ∞) := by
  classical
  refine ⟨fun ⟨S, hS, hSc⟩ ↦ hS.vertexCoverNum_le.trans
    (by rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast hSc), fun hle ↦ ?_⟩
  rcases G.vertexCoverNum_exists with ⟨S, hSc, hS⟩; have hfin : S.Finite := Set.toFinite S
  exact ⟨hfin.toFinset, by simpa using hS, Nat.cast_le.mp
    (by rw [← Set.encard_coe_eq_coe_finsetCard, hfin.coe_toFinset, hSc]; exact hle)⟩
private lemma vertexCoverNum_eq_of_iso {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (e : G₁ ≃g G₂) : G₁.vertexCoverNum = G₂.vertexCoverNum :=
  le_antisymm
    (let ⟨_, hSc, hS⟩ := G₂.vertexCoverNum_exists
     hSc ▸ e.symm.injective.encard_image _ ▸
       ((isVertexCover_image_iso e.symm).mpr hS).vertexCoverNum_le)
    (let ⟨_, hSc, hS⟩ := G₁.vertexCoverNum_exists
     hSc ▸ e.injective.encard_image _ ▸ ((isVertexCover_image_iso e).mpr hS).vertexCoverNum_le)
/-- Removing a crown decomposition `(C, H)` reduces the vertex cover number of `G` by `|H|`. -/
theorem crown_vertexCoverNum_eq {V : Type*} [Finite V] (G : SimpleGraph V) {C H : Finset V}
    (hcrown : IsCrownDecomposition G (C : Set V) (H : Set V)) :
    G.vertexCoverNum = (#H : ℕ∞) + (G.induce {v : V | v ∉ C ∧ v ∉ H}).vertexCoverNum := by
  classical
  let G' := G.induce {v : V | v ∉ C ∧ v ∉ H}
  rcases G.vertexCoverNum_exists with ⟨S₀, hS₀c, _⟩
  rcases G'.vertexCoverNum_exists with ⟨S₁, hS₁c, _⟩
  have h0 : G.vertexCoverNum = (#(Set.toFinite S₀).toFinset : ℕ∞) := by
    rw [← hS₀c, ← Set.encard_coe_eq_coe_finsetCard, (Set.toFinite S₀).coe_toFinset]
  have h1 : G'.vertexCoverNum = (#(Set.toFinite S₁).toFinset : ℕ∞) := by
    rw [← hS₁c, ← Set.encard_coe_eq_coe_finsetCard, (Set.toFinite S₁).coe_toFinset]
  have hk : ∀ k : ℕ, G.vertexCoverNum ≤ k ↔ #H ≤ k ∧ G'.vertexCoverNum ≤ (k - #H : ℕ) := fun k ↦ by
    simpa only [exists_vc_iff_vertexCoverNum_le] using crown_vertexCover_reduction G hcrown k
  have ha := (hk #(Set.toFinite S₀).toFinset).mp (h0 ▸ le_rfl)
  have hb := (hk (#H + #(Set.toFinite S₁).toFinset)).mpr
    ⟨Nat.le_add_right _ _, by rw [h1]; exact_mod_cast (by omega)⟩
  rw [h1] at ha; rw [h0] at hb; rw [h0, h1, ← Nat.cast_add]
  exact congrArg Nat.cast (by have := Nat.cast_le.mp ha.2; have := Nat.cast_le.mp hb; omega)
/-- **Abu-Khzam–Fellows Crown Decomposition Lemma**: any finite simple graph `G` with no isolated
vertices and `|V| > 3k` has either a `(k + 1)`-edge matching or a crown decomposition `(C, H)`
with nonempty crown `C` and nonempty head `H`. -/
theorem crownDecomposition_lemma {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) (h_noIso : ∀ v : V, ∃ w : V, G.Adj v w)
    (hcard : 3 * k < Fintype.card V) :
    (∃ M : G.Subgraph, M.IsMatching ∧ k + 1 ≤ M.edgeSet.ncard) ∨
      ∃ C H : Finset V, IsCrownDecomposition G (C : Set V) (H : Set V) := by
  classical
  let sizes : Finset ℕ := (range (#G.edgeFinset + 1)).filter fun m ↦
    ∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = m
  have h0_mem : 0 ∈ sizes := mem_filter.mpr
    ⟨mem_range.mpr (Nat.succ_pos _), ⊥, by simp [Subgraph.IsMatching], by simp⟩
  let m₁ := sizes.max' ⟨0, h0_mem⟩
  rcases (mem_filter.mp (max'_mem sizes ⟨0, h0_mem⟩)).2 with ⟨M₁, hM₁, hM₁card⟩
  have hm₁_max : ∀ M : G.Subgraph, M.IsMatching → M.edgeSet.ncard ≤ m₁ := fun M hM ↦
    le_max' sizes M.edgeSet.ncard (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (by
      rw [Set.ncard_eq_toFinset_card']
      exact card_le_card fun _ he ↦ G.mem_edgeFinset.mpr
        (M.edgeSet_subset (Set.mem_toFinset.mp he)))), M, hM, rfl⟩)
  by_cases hk : k + 1 ≤ M₁.edgeSet.ncard; · exact Or.inl ⟨M₁, hM₁, hk⟩
  right
  let U : Finset V := M₁.verts.toFinset; let I : Finset V := univ \ U
  have hU_card : #U ≤ 2 * M₁.edgeSet.ncard := by
    rw [Set.ncard_eq_toFinset_card']; exact matching_verts_le_two_mul_edges hM₁
  have hIU_card : #I + #U = Fintype.card V := by
    simpa [I] using card_sdiff_add_card_eq_card (subset_univ U)
  have hI_gt_m1 : m₁ < #I := by omega
  have hI_indep : G.IsIndepSet (I : Set V) := fun u hu v hv _ hadj ↦ by
    have huM : u ∉ M₁.verts := by simpa [I, U] using hu
    have hvM : v ∉ M₁.verts := by simpa [I, U] using hv
    have hdisj : Disjoint M₁.support (G.subgraphOfAdj hadj).support := by
      rw [hM₁.support_eq_verts, Set.disjoint_left]; intro x _ hx2
      have hx' := Subgraph.support_subset_verts _ hx2
      rw [subgraphOfAdj_verts] at hx'; rcases hx' with rfl | rfl <;> contradiction
    have hsub : M₁.edgeSet ⊂ (M₁ ⊔ G.subgraphOfAdj hadj).edgeSet :=
      (Set.ssubset_iff_of_subset (Subgraph.edgeSet_mono le_sup_left)).mpr
        ⟨s(u, v), Subgraph.mem_edgeSet.mpr (Or.inr ((G.subgraphOfAdj_adj hadj u v).mpr rfl)),
          fun h ↦ huM (M₁.mem_edgeSet.mp h).fst_mem⟩
    have := hm₁_max _ (hM₁.sup (Subgraph.IsMatching.subgraphOfAdj hadj) hdisj)
    have := Set.ncard_lt_ncard hsub (Set.toFinite _); omega
  have hIU_disj : Disjoint (I : Set V) (U : Set V) := disjoint_coe.mpr disjoint_sdiff_self_left
  have hB_bip := G.between_isBipartiteWith hIU_disj
  rcases konig_bipartiteWith hB_bip with ⟨M₂, S, hM₂, hS, hcardM₂⟩
  have hS_le_m1 : #S ≤ m₁ := by
    rw [← hcardM₂, ← show (M₂.map (Hom.ofLE G.between_le)).edgeSet = M₂.edgeSet by
      ext e; induction e using Sym2.ind with | h a b => simp [Subgraph.mem_edgeSet]]
    exact hm₁_max _ (hM₂.map_ofLE G.between_le)
  let C : Finset V := I \ S; let H : Finset V := U ∩ S
  have hC_ne : (C : Set V).Nonempty := by
    have := card_le_card (inter_subset_right (s₁ := I) (s₂ := S))
    have := card_sdiff_add_card_inter I S
    exact coe_nonempty.mpr (card_pos.mp (by dsimp [C]; omega))
  have hNC : ∀ c ∈ (C : Set V), ∀ v, G.Adj c v → v ∈ (H : Set V) := fun c hc v hcv ↦ by
    rcases mem_sdiff.mp (mem_coe.mp hc) with ⟨hcI, hcS⟩
    have hvU : v ∈ U := by
      by_contra hvU; exact hI_indep hcI (mem_sdiff.mpr ⟨mem_univ v, hvU⟩) hcv.ne hcv
    exact mem_coe.mpr (mem_inter.mpr
      ⟨hvU, (hS (between_adj.mpr ⟨hcv, Or.inl ⟨hcI, hvU⟩⟩)).resolve_left hcS⟩)
  have hH_ne : (H : Set V).Nonempty :=
    let ⟨c, hc⟩ := hC_ne; let ⟨w, hcw⟩ := h_noIso c; ⟨w, hNC c hc w hcw⟩
  have hS_verts : (S : Set V) ⊆ M₂.verts := by
    have hle := matching_edges_le_cover hM₂ (fun _ hx ↦ Set.mem_toFinset.mp (mem_inter.mp hx).2)
      fun _ _ hab ↦ (hS (M₂.adj_sub hab)).elim
        (fun ha ↦ Or.inl (mem_inter.mpr ⟨ha, Set.mem_toFinset.mpr hab.fst_mem⟩))
        (fun hb ↦ Or.inr (mem_inter.mpr ⟨hb, Set.mem_toFinset.mpr hab.snd_mem⟩))
    rw [hcardM₂] at hle
    have hEq := eq_of_subset_of_card_le inter_subset_left hle
    intro _ hx; exact Set.mem_toFinset.mp (mem_inter.mp (hEq.symm ▸ hx)).2
  have hM₂_no_both : ∀ ⦃u v : V⦄, M₂.Adj u v → ¬ (u ∈ S ∧ v ∈ S) := fun u v huv ⟨huS, hvS⟩ ↦ by
    have hle := matching_edges_le_cover hM₂ (fun _ hx ↦ hS_verts (erase_subset _ _ hx))
      fun a b hab ↦ (hS (M₂.adj_sub hab)).elim
        (fun ha ↦ if hau : a = u then by
            subst hau; obtain rfl := hM₂.eq_of_adj_left huv hab
            exact Or.inr (mem_erase.mpr ⟨huv.ne.symm, hvS⟩)
          else Or.inl (mem_erase.mpr ⟨hau, ha⟩))
        (fun hb ↦ if hbu : b = u then by
            subst hbu; obtain rfl := hM₂.eq_of_adj_right hab huv.symm
            exact Or.inl (mem_erase.mpr ⟨huv.ne.symm, hvS⟩)
          else Or.inr (mem_erase.mpr ⟨hbu, hb⟩))
    rw [hcardM₂] at hle; have := card_erase_lt_of_mem huS; omega
  have hM₂_stay : ∀ ⦃u v : V⦄, M₂.Adj u v → u ∈ (C ∪ H : Finset V) → v ∈ (C ∪ H : Finset V) :=
    fun _ _ huv huCH ↦ (mem_union.mp huCH).elim
      (fun huC ↦ mem_union_right _ (mem_inter.mpr ⟨mem_coe.mp
        (hB_bip.mem_of_mem_adj (mem_sdiff.mp huC).1 (M₂.adj_sub huv)),
        (hS (M₂.adj_sub huv)).resolve_left (mem_sdiff.mp huC).2⟩))
      (fun huH ↦ mem_union_left _ (mem_sdiff.mpr ⟨mem_coe.mp
        (hB_bip.mem_of_mem_adj' (mem_inter.mp huH).1 (M₂.adj_sub huv.symm)),
        fun hvS ↦ hM₂_no_both huv ⟨(mem_inter.mp huH).2, hvS⟩⟩))
  let S₃ : Set V := M₂.verts ∩ ((C ∪ H : Finset V) : Set V)
  have hM₂_ind : (M₂.induce S₃).IsMatching := fun x hx ↦ by
    rw [Subgraph.induce_verts] at hx; rcases hM₂ hx.1 with ⟨y, hxy, hyuniq⟩
    exact ⟨y, ⟨hx, ⟨hxy.snd_mem, mem_coe.mpr (hM₂_stay hxy (mem_coe.mp hx.2))⟩, hxy⟩,
      fun z hxz ↦ hyuniq z hxz.2.2⟩
  have hside : ∀ x ∈ ((C ∪ H : Finset V) : Set V),
      (x ∈ (I : Set V) → x ∈ (C : Set V)) ∧ (x ∈ (U : Set V) → x ∈ (H : Set V)) := fun _ hx ↦
    ⟨fun hxI ↦ (mem_union.mp (mem_coe.mp hx)).elim mem_coe.mpr fun h ↦
      (Set.disjoint_left.mp hIU_disj hxI (mem_coe.mp (mem_inter.mp h).1)).elim,
     fun hxU ↦ (mem_union.mp (mem_coe.mp hx)).elim (fun h ↦
      (Set.disjoint_right.mp hIU_disj hxU (mem_coe.mp (mem_sdiff.mp h).1)).elim) mem_coe.mpr⟩
  refine ⟨C, H, hC_ne, hH_ne, Set.disjoint_of_subset (coe_subset.mpr sdiff_subset)
    (coe_subset.mpr inter_subset_left) hIU_disj,
    fun _ hu _ hv hne hadj ↦ hI_indep (sdiff_subset hu) (sdiff_subset hv) hne hadj, hNC,
    (M₂.induce S₃).map (Hom.ofLE G.between_le), hM₂_ind.map_ofLE G.between_le,
    fun h hhH ↦ ?_, fun u v huv ↦ ?_⟩
  · rcases hM₂ (hS_verts (mem_inter.mp (mem_coe.mp hhH)).2) with ⟨c, hhc, _⟩
    have hhCH : h ∈ (C ∪ H : Finset V) := mem_union_right _ (mem_coe.mp hhH)
    exact Subgraph.Adj.fst_mem (v := c) ⟨h, c,
      ⟨⟨hhc.fst_mem, mem_coe.mpr hhCH⟩, ⟨hhc.snd_mem, mem_coe.mpr (hM₂_stay hhc hhCH)⟩, hhc⟩,
      rfl, rfl⟩
  · rcases huv with ⟨u', v', ⟨⟨_, hu'CH⟩, ⟨_, hv'CH⟩, huv'⟩, rfl, rfl⟩
    dsimp only [Hom.coe_ofLE, id_eq]
    rcases hB_bip.mem_of_adj (M₂.adj_sub huv') with ⟨huI, hvU⟩ | ⟨huU, hvI⟩
    · exact Or.inl ⟨(hside u' hu'CH).1 huI, (hside v' hv'CH).2 hvU⟩
    · exact Or.inr ⟨(hside u' hu'CH).2 huU, (hside v' hv'CH).1 hvI⟩
private lemma crown_matching_card {V : Type*} [Finite V] {G : SimpleGraph V} {C H : Finset V}
    (hcrown : IsCrownDecomposition G (C : Set V) (H : Set V)) :
    ∃ M : G.Subgraph, M.IsMatching ∧
      M.verts ⊆ (C : Set V) ∪ (H : Set V) ∧ M.edgeSet.ncard = #H := by
  classical
  let _ := Fintype.ofFinite V; rcases hcrown with ⟨_, _, hdisj, _, _, M, hM, hHM, hMe⟩
  have hdisjHC := disjoint_left.mp (disjoint_coe.mp hdisj.symm)
  refine ⟨M, hM, fun _ hx ↦ let ⟨_, hxy, _⟩ := hM hx; (hMe hxy).imp And.left And.left, ?_⟩
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, ← Fintype.card_coe H]
  symm; refine Fintype.card_of_bijective (f := fun z : H ↦ hM.toEdge ⟨z.1, hHM z.2⟩) ⟨?_, ?_⟩
  · intro a b hab
    rcases hM (hHM a.2) with ⟨_, ha, _⟩; rcases hM (hHM b.2) with ⟨cb, hb, _⟩
    have hcb : cb ∈ C := (hMe hb).elim (fun h ↦ absurd h.1 (hdisjHC b.2)) fun h ↦ h.2
    rcases Sym2.eq_iff.mp (congrArg Subtype.val ((hM.toEdge_eq_of_adj ha).symm.trans
      (hab.trans (hM.toEdge_eq_of_adj hb)))) with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Subtype.ext h1
    · exact absurd (h1 ▸ hcb) (hdisjHC a.2)
  · rintro ⟨e, he⟩; induction e using Sym2.ind with | h u v =>
    have huv := Subgraph.mem_edgeSet.mp he
    rcases hMe huv with ⟨_, hv⟩ | ⟨hu, _⟩
    · exact ⟨⟨v, hv⟩, by simpa [Sym2.eq_swap] using hM.toEdge_eq_of_adj huv.symm⟩
    · exact ⟨⟨u, hu⟩, hM.toEdge_eq_of_adj huv⟩
/-- **Crown `3k` Vertex-Cover Kernel**: every finite simple graph `G` decomposes into a crown-free
induced core `G[R]` with no isolated vertices and a disjoint head set `H` saturated by a matching
in `G \ R` of size `|H|`, satisfying `τ(G) = |H| + τ(G[R])`, preserving `k`-vertex-cover existence
with reduced parameter `k - |H|`, and obeying `|R| ≤ 3(k - |H|)` whenever `τ(G) ≤ k`. -/
theorem crown_vertexCover_3k_kernel {V : Type*} [Finite V] (G : SimpleGraph V) (k : ℕ) :
    ∃ (R H : Finset V), Disjoint R H ∧
      (∃ M : G.Subgraph, M.IsMatching ∧ M.verts ⊆ (Rᶜ : Set V) ∧ M.edgeSet.ncard = #H) ∧
      G.vertexCoverNum = (#H : ℕ∞) + (G.induce (R : Set V)).vertexCoverNum ∧
      (∀ v : R, ∃ w : R, (G.induce (R : Set V)).Adj v w) ∧
      (¬ ∃ C' H' : Finset R,
        IsCrownDecomposition (G.induce (R : Set V)) (C' : Set R) (H' : Set R)) ∧
      ((∃ S : Finset V, G.IsVertexCover (S : Set V) ∧ #S ≤ k) ↔
        #H ≤ k ∧ ∃ S' : Finset R, (G.induce (R : Set V)).IsVertexCover (S' : Set R) ∧
          #S' ≤ k - #H) ∧
      ((∃ S : Finset V, G.IsVertexCover (S : Set V) ∧ #S ≤ k) →
        #H ≤ k ∧ #R ≤ 3 * (k - #H)) := by
  classical
  let _ := Fintype.ofFinite V
  let P : Finset V × Finset V → Prop := fun p ↦ Disjoint p.1 p.2 ∧
    (∃ M : G.Subgraph, M.IsMatching ∧ M.verts ⊆ (p.1ᶜ : Set V) ∧ M.edgeSet.ncard = #p.2) ∧
    G.vertexCoverNum = (#p.2 : ℕ∞) + (G.induce (p.1 : Set V)).vertexCoverNum
  let eU : G ≃g G.induce ((univ : Finset V) : Set V) :=
    { toFun := fun v ↦ ⟨v, mem_univ v⟩, invFun := Subtype.val,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := fun {_ _} ↦ Iff.rfl }
  have hinit : (univ, ∅) ∈ univ.filter P := mem_filter.mpr ⟨mem_univ _, disjoint_empty_right _,
    ⟨⊥, by simp [Subgraph.IsMatching], by simp, by simp⟩,
    by simpa using vertexCoverNum_eq_of_iso eU⟩
  rcases exists_min_image (univ.filter P) (fun p ↦ #p.1) ⟨_, hinit⟩ with ⟨⟨R, H⟩, hRH_mem, hRH_min⟩
  rcases (mem_filter.mp hRH_mem).2 with ⟨hdisj, ⟨M, hM, hMv, hMc⟩, hvcG⟩
  dsimp only at hdisj hMv hMc hvcG hRH_min
  have hnoI : ∀ v : R, ∃ w : R, (G.induce (R : Set V)).Adj v w := by
    by_contra h; push Not at h; rcases h with ⟨v, hv⟩; let R' : Finset V := R.erase v.1
    let emb : R' → R := fun y ↦ ⟨y.1, erase_subset _ _ y.2⟩
    have hemb : Function.Injective emb := fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : R → V) h)
    have hvc_eq :
        (G.induce (R : Set V)).vertexCoverNum = (G.induce (R' : Set V)).vertexCoverNum := by
      refine le_antisymm ?_ ?_
      · rcases (G.induce (R' : Set V)).vertexCoverNum_exists with ⟨S', hS'c, hS'⟩
        rw [← hS'c, ← hemb.encard_image]; refine IsVertexCover.vertexCoverNum_le fun {a b} hab ↦ ?_
        have ha : a.1 ∈ R' := mem_erase.mpr ⟨fun h ↦ hv b (Subtype.ext h ▸ hab), a.2⟩
        have hb : b.1 ∈ R' := mem_erase.mpr ⟨fun h ↦ hv a (Subtype.ext h ▸ hab.symm), b.2⟩
        exact (hS' (show (G.induce (R' : Set V)).Adj ⟨a.1, ha⟩ ⟨b.1, hb⟩ from hab)).imp
          (fun h ↦ ⟨⟨a.1, ha⟩, h, rfl⟩) (fun h ↦ ⟨⟨b.1, hb⟩, h, rfl⟩)
      · rcases (G.induce (R : Set V)).vertexCoverNum_exists with ⟨S, hSc, hS⟩
        refine (show (G.induce (R' : Set V)).IsVertexCover (emb ⁻¹' S) from fun {a b} hab ↦
          hS hab).vertexCoverNum_le.trans ?_
        rw [← hSc, ← hemb.encard_image]; exact Set.encard_le_encard (Set.image_preimage_subset ..)
    have hmem' : (R', H) ∈ univ.filter P := mem_filter.mpr ⟨mem_univ _,
      disjoint_of_subset_left (erase_subset _ _) hdisj,
      ⟨M, hM, hMv.trans (Set.compl_subset_compl.mpr (coe_subset.mpr (erase_subset _ _))), hMc⟩,
      hvcG.trans (by rw [hvc_eq])⟩
    have hle := hRH_min (R', H) hmem'; dsimp only [R'] at hle
    have := card_erase_lt_of_mem v.2; omega
  have hnoC : ¬ ∃ C' H' : Finset R,
      IsCrownDecomposition (G.induce (R : Set V)) (C' : Set R) (H' : Set R) := by
    rintro ⟨C, H₁, hcrown⟩
    let C₀ : Finset V := C.image Subtype.val; let H₀ : Finset V := H₁.image Subtype.val
    let R' : Finset V := R \ (C₀ ∪ H₀)
    have hH₀card : #H₀ = #H₁ := card_image_of_injective _ Subtype.val_injective
    have hCHsub : C₀ ∪ H₀ ⊆ R := union_subset
      (fun _ hx ↦ by rcases mem_image.mp hx with ⟨a, _, rfl⟩; exact a.2)
      (fun _ hx ↦ by rcases mem_image.mp hx with ⟨a, _, rfl⟩; exact a.2)
    rcases crown_matching_card hcrown with ⟨M₁, hM₁, hM₁v, hM₁c⟩
    let M₀ : G.Subgraph := M₁.map (Embedding.induce (R : Set V) (G := G)).toHom
    have hM₀ : M₀.IsMatching := by
      rintro _ ⟨x, hx, rfl⟩; rcases hM₁ hx with ⟨y, hxy, hyu⟩
      exact ⟨y.1, ⟨x, y, hxy, rfl, rfl⟩, fun _ ⟨x', y', hx'y', hx', hz⟩ ↦ by
        have := Subtype.ext hx'; subst this; exact hz ▸ congrArg Subtype.val (hyu y' hx'y')⟩
    have hM₀v : M₀.verts ⊆ ((C₀ ∪ H₀ : Finset V) : Set V) := by
      rintro _ ⟨x, hx, rfl⟩; rw [coe_union]; exact (hM₁v hx).imp
        (fun h ↦ mem_coe.mpr (mem_image_of_mem _ h)) (fun h ↦ mem_coe.mpr (mem_image_of_mem _ h))
    have hM₀c : M₀.edgeSet.ncard = #H₀ := by
      have hEq : M₀.edgeSet = Sym2.map (Subtype.val : R → V) '' M₁.edgeSet := by
        ext e; induction e using Sym2.ind with | h a b =>
        simp only [M₀, Subgraph.mem_edgeSet, Subgraph.map_adj, Set.mem_image, Sym2.exists]
        refine ⟨fun ⟨x, y, hxy, hxa, hyb⟩ ↦ ⟨x, y, hxy, by rw [← hxa, ← hyb]; rfl⟩,
          fun ⟨x, y, hxy, heq⟩ ↦ ?_⟩
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨x, y, hxy, rfl, rfl⟩
        · exact ⟨y, x, hxy.symm, rfl, rfl⟩
      have hinj : Function.Injective (Sym2.map (Subtype.val : R → V)) :=
        Sym2.map.injective Subtype.val_injective
      rw [hEq, Set.ncard_image_of_injective M₁.edgeSet hinj, hM₁c, hH₀card]
    have hdisjV : Disjoint M₀.verts M.verts :=
      Set.disjoint_of_subset (hM₀v.trans (coe_subset.mpr hCHsub)) hMv disjoint_compl_right
    have hdisjE : Disjoint M₀.edgeSet M.edgeSet := Set.disjoint_left.mpr fun e h0 h2 ↦ by
      induction e using Sym2.ind with | h _ _ =>
      exact Set.disjoint_left.mp hdisjV (M₀.mem_edgeSet.mp h0).fst_mem (M.mem_edgeSet.mp h2).fst_mem
    have hdisjH : Disjoint H₀ H := disjoint_of_subset_left (subset_union_right.trans hCHsub) hdisj
    let eIso : ((G.induce (R : Set V)).induce {v : R | v ∉ C ∧ v ∉ H₁}) ≃g G.induce (R' : Set V) :=
      { toFun := fun x ↦ ⟨x.1.1, mem_sdiff.mpr ⟨x.1.2, fun h ↦ by
          rcases mem_union.mp h with h | h <;> rcases mem_image.mp h with ⟨a, ha, hax⟩ <;>
            have : a = x.1 := Subtype.ext hax <;> subst this
          · exact x.2.1 ha
          · exact x.2.2 ha⟩⟩
        invFun := fun y ↦ ⟨⟨y.1, (mem_sdiff.mp y.2).1⟩,
          fun h ↦ (mem_sdiff.mp y.2).2 (mem_union_left _ (mem_image_of_mem _ h)),
          fun h ↦ (mem_sdiff.mp y.2).2 (mem_union_right _ (mem_image_of_mem _ h))⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := fun {_ _} ↦ Iff.rfl }
    have hvc' : G.vertexCoverNum = (#(H₀ ∪ H) : ℕ∞) + (G.induce (R' : Set V)).vertexCoverNum := calc
      G.vertexCoverNum = (#H : ℕ∞) + ((#H₁ : ℕ∞) +
          ((G.induce (R : Set V)).induce {v : R | v ∉ C ∧ v ∉ H₁}).vertexCoverNum) := by
        rw [hvcG, crown_vertexCoverNum_eq _ hcrown]; rfl
      _ = (#H : ℕ∞) + ((#H₁ : ℕ∞) + (G.induce (R' : Set V)).vertexCoverNum) :=
        congrArg (fun t ↦ (#H : ℕ∞) + ((#H₁ : ℕ∞) + t)) (vertexCoverNum_eq_of_iso eIso)
      _ = (#(H₀ ∪ H) : ℕ∞) + (G.induce (R' : Set V)).vertexCoverNum := by
        rw [← hH₀card, card_union_of_disjoint hdisjH, Nat.cast_add, ← add_assoc, add_comm (#H : ℕ∞)]
    have hmem' : (R', H₀ ∪ H) ∈ univ.filter P := mem_filter.mpr ⟨mem_univ _,
      disjoint_union_right.mpr ⟨disjoint_of_subset_right subset_union_right
        disjoint_sdiff_self_left, disjoint_of_subset_left sdiff_subset hdisj⟩,
      ⟨M₀ ⊔ M, hM₀.sup hM (by rw [hM₀.support_eq_verts, hM.support_eq_verts]; exact hdisjV),
        fun _ hx ↦ hx.elim (fun h0 hxR' ↦ (mem_sdiff.mp hxR').2 (mem_coe.mp (hM₀v h0)))
          (fun h2 hxR' ↦ hMv h2 (sdiff_subset hxR')),
        by rw [Subgraph.edgeSet_sup, Set.ncard_union_eq hdisjE (Set.toFinite _) (Set.toFinite _),
            hM₀c, hMc, card_union_of_disjoint hdisjH]⟩, hvc'⟩
    rcases hcrown.1 with ⟨c, hc⟩
    have hlt : #R' < #R := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset,
      fun heq ↦ (mem_sdiff.mp (show c.1 ∈ R' from heq.symm ▸ c.2)).2
        (mem_union_left _ (mem_image_of_mem _ hc))⟩)
    have hle := hRH_min (R', H₀ ∪ H) hmem'; dsimp only at hle; omega
  have heqv : (∃ S : Finset V, G.IsVertexCover (S : Set V) ∧ #S ≤ k) ↔
      #H ≤ k ∧ ∃ S' : Finset R,
        (G.induce (R : Set V)).IsVertexCover (S' : Set R) ∧ #S' ≤ k - #H := by
    rw [exists_vc_iff_vertexCoverNum_le, exists_vc_iff_vertexCoverNum_le, hvcG]
    rcases (G.induce (R : Set V)).vertexCoverNum_exists with ⟨S₁, hS₁c, _⟩
    have hfin : S₁.Finite := Set.toFinite S₁
    rw [← hS₁c, ← hfin.coe_toFinset, Set.encard_coe_eq_coe_finsetCard, ← Nat.cast_add]
    exact_mod_cast (show #H + #hfin.toFinset ≤ k ↔ #H ≤ k ∧ #hfin.toFinset ≤ k - #H by omega)
  refine ⟨R, H, hdisj, ⟨M, hM, hMv, hMc⟩, hvcG, hnoI, hnoC, heqv, fun h ↦ ?_⟩
  rcases heqv.mp h with ⟨hHle, S', hS', hS'c⟩; refine ⟨hHle, ?_⟩; by_contra hgt
  rcases crownDecomposition_lemma (G.induce (R : Set V)) (k - #H) hnoI
    (by simpa [Fintype.card_coe] using not_le.mp hgt) with ⟨M', hM', hM'c⟩ | hcr
  · have := matching_edges_le_vc hM' hS'; omega
  · exact hnoC hcr
end CrownKernel

/-! ### 4. Nemhauser–Trotter Half-Integrality, Persistence, and `2k` Vertex-Cover Kernel -/
section NemhauserTrotter
/-- A **fractional vertex cover** of `G` is `x : V → ℚ` with `0 ≤ x v` and `1 ≤ x u + x v` on
every edge `{u, v}`. -/
def IsFractionalVertexCover {V : Type*} (G : SimpleGraph V) (x : V → ℚ) : Prop :=
  (∀ v, 0 ≤ x v) ∧ ∀ ⦃u v⦄, G.Adj u v → 1 ≤ x u + x v
/-- Definitional unfolding of `IsFractionalVertexCover`. -/
lemma isFractionalVertexCover_def {V : Type*} (G : SimpleGraph V) (x : V → ℚ) :
    IsFractionalVertexCover G x = ((∀ v, 0 ≤ x v) ∧ ∀ ⦃u v⦄, G.Adj u v → 1 ≤ x u + x v) := by rfl
/-- Equivalence characterization of `IsFractionalVertexCover`. -/
@[simp, grind =]
lemma isFractionalVertexCover_iff {V : Type*} {G : SimpleGraph V} {x : V → ℚ} :
    IsFractionalVertexCover G x ↔ (∀ v, 0 ≤ x v) ∧ ∀ ⦃u v⦄, G.Adj u v → 1 ≤ x u + x v := by rfl
/-- **Nemhauser–Trotter Half-Integrality Theorem**: every finite simple graph admits an optimal
fractional vertex cover taking values exclusively in `{0, 1/2, 1}`. -/
theorem nemhauserTrotter_halfIntegral_lpOpt {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ x : V → ℚ, IsFractionalVertexCover G x ∧ (∀ v, x v = 0 ∨ x v = 1 / 2 ∨ x v = 1) ∧
      ∀ y : V → ℚ, IsFractionalVertexCover G y → ∑ v, x v ≤ ∑ v, y v := by
  classical
  let D := G.bipartiteDoubleCover
  rcases konig_bipartiteWith G.isBipartiteWith_bipartiteDoubleCover with ⟨M, S, hM, hS, hcard⟩
  let x : V → ℚ := fun v ↦
    (if Sum.inl v ∈ S then (1 / 2 : ℚ) else 0) + (if Sum.inr v ∈ S then (1 / 2 : ℚ) else 0)
  refine ⟨x, ⟨fun v ↦ by dsimp [x]; split_ifs <;> norm_num, fun {u v} huv ↦ by
    have h1 : Sum.inl u ∈ S ∨ Sum.inr v ∈ S := by
      simpa using hS (show D.Adj (.inl u) (.inr v) from huv)
    have h2 : Sum.inr u ∈ S ∨ Sum.inl v ∈ S := by
      simpa using hS (show D.Adj (.inr u) (.inl v) from huv)
    dsimp only [x]; rcases h1 with _ | _ <;> rcases h2 with _ | _ <;>
      simp only [*, ↓reduceIte] <;> split_ifs <;> norm_num⟩,
    fun v ↦ by dsimp [x]; split_ifs <;> simp; norm_num, fun y hy ↦ ?_⟩
  have hsum_x : ∑ v : V, x v = (1 / 2 : ℚ) * (#S : ℚ) := by
    rw [← show (∑ z : V ⊕ V, if z ∈ S then (1 / 2 : ℚ) else 0) = (1 / 2 : ℚ) * (#S : ℚ) by
      simp [sum_ite_mem, mul_comm], Fintype.sum_sum_type, ← sum_add_distrib]
  let y' : V ⊕ V → ℚ := Sum.elim y y
  have hy' : ∀ z, 0 ≤ y' z := fun | .inl v => hy.1 v | .inr v => hy.1 v
  have hsum_y : ∑ z : V ⊕ V, y' z = 2 * ∑ v : V, y v := by
    rw [Fintype.sum_sum_type]; simp [y', two_mul]
  let g : V ⊕ V → Sym2 (V ⊕ V) := fun z ↦
    if hz : z ∈ M.verts then (hM.toEdge ⟨z, hz⟩ : Sym2 (V ⊕ V)) else s(z, z)
  have hmem : ∀ {u v}, M.Adj u v → u ∈ M.verts.toFinset.filter fun z ↦ g z = s(u, v) :=
    fun {u v} huv ↦ mem_filter.mpr ⟨Set.mem_toFinset.mpr huv.fst_mem, by
      simp only [g, huv.fst_mem, ↓reduceDIte]; exact congrArg Subtype.val (hM.toEdge_eq_of_adj huv)⟩
  have hfib : (#M.edgeSet.toFinset : ℚ) ≤ ∑ z : V ⊕ V, y' z := calc
    (#M.edgeSet.toFinset : ℚ) = ∑ _e ∈ M.edgeSet.toFinset, (1 : ℚ) := by simp
    _ ≤ ∑ e ∈ M.edgeSet.toFinset, ∑ z ∈ M.verts.toFinset with g z = e, y' z :=
        sum_le_sum fun e he ↦ by
          induction e using Sym2.ind with | h a b =>
          have hab : M.Adj a b := M.mem_edgeSet.mp (Set.mem_toFinset.mp he)
          have hpair : ({a, b} : Finset (V ⊕ V)) ⊆ M.verts.toFinset.filter fun z ↦ g z = s(a, b) :=
            fun z hz ↦ (mem_insert.mp hz).elim (fun h ↦ by rw [h]; exact hmem hab) fun h ↦ by
              rw [mem_singleton.mp h]; simpa [Sym2.eq_swap] using hmem hab.symm
          calc (1 : ℚ) ≤ y' a + y' b := by
                have hD : D.Adj a b := M.adj_sub hab
                rcases a with _ | _ <;> rcases b with _ | _ <;>
                  first | exact hD.elim | exact hy.2 hD
            _ = ∑ z ∈ ({a, b} : Finset (V ⊕ V)), y' z :=
                (sum_pair (D.ne_of_adj (M.adj_sub hab))).symm
            _ ≤ _ := sum_le_sum_of_subset_of_nonneg hpair fun z _ _ ↦ hy' z
    _ = ∑ z ∈ M.verts.toFinset, y' z := sum_fiberwise_of_maps_to (fun z hz ↦ by
        have hzM : z ∈ M.verts := Set.mem_toFinset.mp hz; simp only [g, hzM, ↓reduceDIte]
        exact Set.mem_toFinset.mpr (hM.toEdge ⟨z, hzM⟩).2) y'
    _ ≤ ∑ z : V ⊕ V, y' z := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ hy' _
  have hcard_eq : (#S : ℚ) = (#M.edgeSet.toFinset : ℚ) :=
    Nat.cast_inj.mpr (by rw [← Set.ncard_eq_toFinset_card']; exact hcard.symm)
  linarith [hsum_x, hsum_y, hfib, hcard_eq]
private lemma halfIntegral_adj_zero_eq_one {V : Type*} {G : SimpleGraph V} {x : V → ℚ}
    (hx : IsFractionalVertexCover G x) (hh : ∀ v, x v = 0 ∨ x v = 1 / 2 ∨ x v = 1)
    {u v : V} (huv : G.Adj u v) (hu : x u = 0) : x v = 1 := by
  have : 1 ≤ x v := by linarith [hx.2 huv]
  rcases hh v with h | h | h <;> linarith
/-- **Nemhauser–Trotter Persistence Theorem**: for any half-integral optimal fractional vertex
cover `x`, `(S \ V₀) ∪ V₁` is a vertex cover of size `≤ |S|` for every vertex cover `S`; hence
some minimum vertex cover contains `V₁` and is disjoint from `V₀`. -/
theorem nemhauserTrotter_persistence {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (x : V → ℚ) (hx_cover : IsFractionalVertexCover G x)
    (hx_half : ∀ v, x v = 0 ∨ x v = 1 / 2 ∨ x v = 1)
    (hx_opt : ∀ y : V → ℚ, IsFractionalVertexCover G y → ∑ v, x v ≤ ∑ v, y v) :
    let V₀ := univ.filter fun v ↦ x v = 0
    let V₁ := univ.filter fun v ↦ x v = 1
    (∀ S : Finset V, G.IsVertexCover (S : Set V) →
      G.IsVertexCover (((S \ V₀) ∪ V₁ : Finset V) : Set V) ∧ #((S \ V₀) ∪ V₁) ≤ #S) ∧
    (∃ Sopt : Finset V, G.IsVertexCover (Sopt : Set V) ∧ (Sopt.card : ℕ∞) = G.vertexCoverNum ∧
      V₁ ⊆ Sopt ∧ Disjoint V₀ Sopt) := by
  intro V₀ V₁
  have hdisj01 : Disjoint V₀ V₁ := disjoint_left.mpr fun v h0 h1 ↦ by
    linarith [(mem_filter.mp h0).2, (mem_filter.mp h1).2]
  have hsingle : ∀ S : Finset V, G.IsVertexCover (S : Set V) →
      G.IsVertexCover (((S \ V₀) ∪ V₁ : Finset V) : Set V) ∧ #((S \ V₀) ∪ V₁) ≤ #S := fun S hS ↦ by
    have hstep : ∀ {a b}, G.Adj a b → a ∈ S → a ∈ (((S \ V₀) ∪ V₁ : Finset V) : Set V) ∨
        b ∈ (((S \ V₀) ∪ V₁ : Finset V) : Set V) := fun {a b} hab ha ↦
      if h0 : a ∈ V₀ then Or.inr (mem_coe.mpr (mem_union_right _ (mem_filter.mpr
        ⟨mem_univ _, halfIntegral_adj_zero_eq_one hx_cover hx_half hab (mem_filter.mp h0).2⟩)))
      else Or.inl (mem_coe.mpr (mem_union_left _ (mem_sdiff.mpr ⟨ha, h0⟩)))
    let A := V₁ \ S; let B := S ∩ V₀
    let y : V → ℚ := fun v ↦ if v ∈ A then 1 / 2 else if v ∈ B then 1 / 2 else x v
    have hhalf : ∀ {a b}, G.Adj a b → a ∈ A → b ∉ A → 1 ≤ y a + y b := fun {a b} hab ha hbA ↦ by
      by_cases hbB : b ∈ B; · dsimp only [y]; simp [ha, hbA, hbB]; norm_num
      · have hb0 : x b ≠ 0 := fun h ↦ hbB (mem_inter.mpr
          ⟨(hS hab).resolve_left (mem_sdiff.mp ha).2, mem_filter.mpr ⟨mem_univ _, h⟩⟩)
        have : (1 / 2 : ℚ) ≤ x b := by
          rcases hx_half b with h | h | h <;> [exact (hb0 h).elim; linarith; linarith]
        dsimp only [y]; simp only [ha, hbA, hbB, ↓reduceIte]; linarith
    have hy_cov : IsFractionalVertexCover G y := ⟨fun v ↦ by
        dsimp [y]; split_ifs <;> [norm_num; norm_num; exact hx_cover.1 v], fun {u v} huv ↦ by
      by_cases huA : u ∈ A
      · by_cases hvA : v ∈ A; · dsimp only [y]; simp [huA, hvA]; norm_num
        · exact hhalf huv huA hvA
      · by_cases hvA : v ∈ A; · rw [add_comm]; exact hhalf huv.symm hvA huA
        · have hle : ∀ w, w ∉ A → x w ≤ y w := fun w hwA ↦ by
            dsimp only [y]; simp only [hwA, ↓reduceIte]
            split_ifs with hwB <;> [linarith [(mem_filter.mp (mem_inter.mp hwB).2).2]; exact le_rfl]
          linarith [hx_cover.2 huv, hle u huA, hle v hvA]⟩
    have hdiff : ∑ v : V, (y v - x v) = (1 / 2 : ℚ) * (#B : ℚ) - (1 / 2 : ℚ) * (#A : ℚ) := by
      have hterm : ∀ v : V, y v - x v =
          (if v ∈ B then (1 / 2 : ℚ) else 0) - (if v ∈ A then (1 / 2 : ℚ) else 0) := fun v ↦ by
        dsimp only [y]; by_cases hA : v ∈ A
        · have hB : v ∉ B := fun h ↦ by linarith [(mem_filter.mp (mem_sdiff.mp hA).1).2,
            (mem_filter.mp (mem_inter.mp h).2).2]
          simp [hA, hB, (mem_filter.mp (mem_sdiff.mp hA).1).2]; norm_num
        · by_cases hB : v ∈ B <;>
            [simp [hA, hB, (mem_filter.mp (mem_inter.mp hB).2).2]; simp [hA, hB]]
      simp_rw [hterm, sum_sub_distrib, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]; ring
    have hAB : #A ≤ #B := (Nat.cast_le (α := ℚ)).mp (by
      have : 0 ≤ ∑ v : V, (y v - x v) := by rw [sum_sub_distrib]; linarith [hx_opt y hy_cov]
      linarith [hdiff])
    refine ⟨fun {u v} huv ↦ (hS huv).elim (hstep huv) fun hv ↦ (hstep huv.symm hv).symm, ?_⟩
    have heq1 : (S \ V₀) ∪ V₁ = (S \ B) ∪ A := by
      ext v; by_cases hv0 : v ∈ V₀
      · have := disjoint_left.mp hdisj01 hv0; by_cases hvS : v ∈ S <;> simp [*, A, B]
      · by_cases hvS : v ∈ S <;> by_cases hv1 : v ∈ V₁ <;> simp [*, A, B]
    have heq2 : S \ V₀ = S \ B := by
      ext v; by_cases hvS : v ∈ S <;> by_cases hv0 : v ∈ V₀ <;> simp [*, B]
    rw [heq1]; have := card_union_le (S \ B) A
    have hsub := card_sdiff_add_card_inter S V₀; rw [heq2] at hsub
    change #(S \ B) + #B = #S at hsub; omega
  refine ⟨hsingle, ?_⟩
  rcases G.vertexCoverNum_exists with ⟨S₀, hS₀c, hS₀⟩; have hS₀f : S₀.Finite := Set.toFinite S₀
  rcases hsingle hS₀f.toFinset (by simpa using hS₀) with ⟨hcov, hcard⟩
  refine ⟨(hS₀f.toFinset \ V₀) ∪ V₁, hcov, le_antisymm ((Nat.cast_le.mpr hcard).trans_eq (by
      rw [← hS₀c, ← Set.encard_coe_eq_coe_finsetCard, hS₀f.coe_toFinset]))
    (hcov.vertexCoverNum_le.trans_eq (Set.encard_coe_eq_coe_finsetCard _)), subset_union_right,
    disjoint_left.mpr fun v hv0 hv ↦ (mem_union.mp hv).elim (fun h ↦ (mem_sdiff.mp h).2 hv0)
      (disjoint_left.mp hdisj01 hv0)⟩
/-- **Nemhauser–Trotter Sharp `2k` Vertex-Cover Kernel**: an optimal half-integral fractional cover
splits `V` into `V₁`, `V₀`, `Vₕ`, preserving `k`-vertex-cover existence with
`|Vₕ| ≤ 2(k - |V₁|)`. -/
theorem nemhauserTrotter_halfIntegral_vertexCoverKernel {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) :
    ∃ x : V → ℚ, IsFractionalVertexCover G x ∧
      (∀ v, x v = 0 ∨ x v = 1 / 2 ∨ x v = 1) ∧
      (∀ y : V → ℚ, IsFractionalVertexCover G y → ∑ v, x v ≤ ∑ v, y v) ∧
      let V₁ := univ.filter fun v ↦ x v = 1
      let Vₕ := univ.filter fun v ↦ x v = 1 / 2
      (((∃ S : Finset V, G.IsVertexCover (S : Set V) ∧ #S ≤ k) ↔
        (#V₁ ≤ k ∧ ∃ S' : Finset Vₕ, (G.induce (Vₕ : Set V)).IsVertexCover (S' : Set Vₕ) ∧
          #S' ≤ k - #V₁)) ∧
       ((∃ S : Finset V, G.IsVertexCover (S : Set V) ∧ #S ≤ k) →
         #V₁ ≤ k ∧ #Vₕ ≤ 2 * (k - #V₁) ∧ #Vₕ ≤ 2 * k)) := by
  classical
  rcases nemhauserTrotter_halfIntegral_lpOpt G with ⟨x, hx_cov, hx_half, hx_opt⟩
  refine ⟨x, hx_cov, hx_half, hx_opt, ?_⟩
  let V₀ := univ.filter fun v ↦ x v = 0; let V₁ := univ.filter fun v ↦ x v = 1
  let Vₕ := univ.filter fun v ↦ x v = 1 / 2
  have hpers := (nemhauserTrotter_persistence G x hx_cov hx_half hx_opt).1
  have hdisj1h : Disjoint V₁ Vₕ := disjoint_left.mpr fun v h1 h2 ↦ by
    linarith [(mem_filter.mp h1).2, (mem_filter.mp h2).2]
  have heqv : (∃ S : Finset V, G.IsVertexCover (S : Set V) ∧ #S ≤ k) ↔ (#V₁ ≤ k ∧
      ∃ S' : Finset Vₕ, (G.induce (Vₕ : Set V)).IsVertexCover (S' : Set Vₕ) ∧ #S' ≤ k - #V₁) := by
    constructor
    · rintro ⟨S, hS, hSc⟩; rcases hpers S hS with ⟨hS'cov, hS'c⟩
      let S' := (S \ V₀) ∪ V₁; have hS'le : #S' ≤ k := hS'c.trans hSc
      refine ⟨(card_le_card subset_union_right).trans hS'le, univ.filter (·.1 ∈ S'),
        fun _ _ huv ↦ by rcases hS'cov huv with h | h <;> [left; right] <;>
          exact mem_filter.mpr ⟨mem_univ _, h⟩, ?_⟩
      have hle : #(univ.filter fun v : Vₕ ↦ v.1 ∈ S') ≤ #(S' \ V₁) := card_le_card_of_injOn
        Subtype.val (fun v hv ↦ mem_sdiff.mpr ⟨(mem_filter.mp hv).2, disjoint_right.mp hdisj1h v.2⟩)
        Subtype.val_injective.injOn
      rw [card_sdiff_of_subset subset_union_right] at hle
      exact hle.trans (Nat.sub_le_sub_right hS'le #V₁)
    · rintro ⟨_, Sh, hSh, hShc⟩
      refine ⟨V₁ ∪ Sh.image Subtype.val, fun {u v} huv ↦ ?_,
        (card_union_le ..).trans (by have := card_image_le (s := Sh) (f := Subtype.val); omega)⟩
      by_cases hu1 : u ∈ V₁; · exact Or.inl (mem_union_left _ hu1)
      by_cases hv1 : v ∈ V₁; · exact Or.inr (mem_union_left _ hv1)
      by_cases hu0 : u ∈ V₀
      · exact Or.inr (mem_union_left _ (mem_filter.mpr
          ⟨mem_univ _, halfIntegral_adj_zero_eq_one hx_cov hx_half huv (mem_filter.mp hu0).2⟩))
      by_cases hv0 : v ∈ V₀
      · exact Or.inl (mem_union_left _ (mem_filter.mpr
          ⟨mem_univ _, halfIntegral_adj_zero_eq_one hx_cov hx_half huv.symm (mem_filter.mp hv0).2⟩))
      have hmem : ∀ w, w ∉ V₀ → w ∉ V₁ → w ∈ Vₕ := fun w hw0 hw1 ↦ mem_filter.mpr ⟨mem_univ _,
        (hx_half w).elim (fun h ↦ (hw0 (mem_filter.mpr ⟨mem_univ _, h⟩)).elim) fun h ↦
          h.elim id fun h ↦ (hw1 (mem_filter.mpr ⟨mem_univ _, h⟩)).elim⟩
      rcases hSh (show (G.induce (Vₕ : Set V)).Adj ⟨u, hmem u hu0 hu1⟩
        ⟨v, hmem v hv0 hv1⟩ from huv) with h | h <;> [left; right] <;>
        exact mem_union_right _ (mem_image_of_mem _ ‹_›)
  refine ⟨heqv, fun ⟨S, hS, hSc⟩ ↦ ?_⟩
  have h1k := (heqv.mp ⟨S, hS, hSc⟩).1; let yS : V → ℚ := fun v ↦ if v ∈ S then 1 else 0
  have hyS : IsFractionalVertexCover G yS := ⟨fun v ↦ by dsimp [yS]; split_ifs <;> norm_num,
    fun {u v} huv ↦ by rcases hS huv with h | h <;> dsimp only [yS] <;>
      simp [mem_coe.mp h] <;> split_ifs <;> norm_num⟩
  have hsum_x : ∑ v : V, x v = (#V₁ : ℚ) + (1 / 2 : ℚ) * (#Vₕ : ℚ) := by
    have hterm : ∀ v : V, x v = (if v ∈ V₁ then (1 : ℚ) else 0) +
        (if v ∈ Vₕ then (1 / 2 : ℚ) else 0) := fun v ↦ by
      rcases hx_half v with h | h | h <;> simp [V₁, Vₕ, h]
    simp_rw [hterm, sum_add_distrib, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_comm,
      one_mul]
  have hq : (#V₁ : ℚ) + (1 / 2 : ℚ) * (#Vₕ : ℚ) ≤ (k : ℚ) := by
    rw [← hsum_x]
    exact (hx_opt yS hyS).trans (by simpa [yS, sum_ite_mem] using (Nat.cast_le (α := ℚ)).mpr hSc)
  have h2k : #Vₕ ≤ 2 * (k - #V₁) :=
    (Nat.cast_le (α := ℚ)).mp (by rw [Nat.cast_mul, Nat.cast_sub h1k]; push_cast; linarith)
  exact ⟨h1k, h2k, h2k.trans (Nat.mul_le_mul_left 2 (Nat.sub_le k #V₁))⟩
end NemhauserTrotter
/-! ### 5. Non-Vacuity and Sharpness Witnesses -/
section Witnesses
private lemma one_le_vc_of_adj {V : Type*} {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    1 ≤ G.vertexCoverNum := by
  by_contra hlt; have h0 := vertexCoverNum_eq_zero.mp (Order.lt_one_iff.mp (not_le.mp hlt))
  exact absurd h (by change G.Adj u v → False; rw [h0]; exact id)
/-- Non-vacuity witness for `IsFixedParameterTractable`, `IsDecidableParam`, and
`HasKernelization` on Boolean-parameterized inputs. -/
theorem fpt_kernelization_paramBool_witness :
    let ea : Bool → List Bool := fun b ↦ [b]; let L : ParamLanguage Bool := {p | p.1 = true}
    IsFixedParameterTractable ea L ∧ IsDecidableParam ea L ∧ HasKernelization ea L := by
  have hfpt : IsFixedParameterTractable (fun b : Bool ↦ [b]) {p | p.1 = true} :=
    (isFixedParameterTractable_iff.mpr (inFPTParam_iff.mpr inFPT_paramBoolFst_witness.1))
  exact ⟨hfpt, fpt_iff_decidable_hasKernelization.mp hfpt⟩
/-- Non-vacuity and sharpness witness for Buss's reduction on the 5-vertex star graph at `k = 2`. -/
theorem buss_starGraph_witness :
    ∃ G : SimpleGraph (Fin 5), (∀ u v, G.Adj u v ↔ u ≠ v ∧ (u = 0 ∨ v = 0)) ∧
      ∃ _ : DecidableRel G.Adj,
        bussHighDegreeSet G 2 = {0} ∧ bussReducedVerts G 2 = ∅ ∧ G.vertexCoverNum = 1 := by
  let G := starGraph (0 : Fin 5)
  let _ : DecidableRel G.Adj := inferInstanceAs (DecidableRel (starGraph _).Adj)
  have hvc : G.IsVertexCover ({0} : Set (Fin 5)) :=
    fun {u v} huv ↦ by rw [starGraph_adj] at huv; rcases huv.2 with rfl | rfl <;> simp
  refine ⟨G, fun _ _ ↦ starGraph_adj, inferInstance,
    by ext v; rw [mem_bussHighDegreeSet, mem_singleton,
        show G.degree v = if v = 0 then 4 else 1 by fin_cases v <;> decide]; split_ifs <;> simp_all,
    by ext v; simp only [mem_bussReducedVerts, notMem_empty, iff_false, not_and, not_exists]
       intro _ w _ hadj; rw [starGraph_adj] at hadj; have : G.degree 0 = 4 := by decide
       rcases hadj.2 with rfl | rfl <;> omega,
    le_antisymm (by simpa using hvc.vertexCoverNum_le)
      (one_le_vc_of_adj (starGraph_adj.mpr ⟨by decide, Or.inl rfl⟩ : G.Adj 0 1))⟩
/-- Non-vacuity witness for `IsCrownDecomposition` on `P₄` with crown `{0, 3}` and head `{1, 2}`. -/
theorem crown_pathGraph_witness :
    ∃ G : SimpleGraph (Fin 4), (∀ u v, G.Adj u v ↔ u.1 + 1 = v.1 ∨ v.1 + 1 = u.1) ∧
      IsCrownDecomposition G ({0, 3} : Set (Fin 4)) ({1, 2} : Set (Fin 4)) ∧
      G.vertexCoverNum = 2 := by
  classical
  let G := pathGraph 4
  have h01 : G.Adj 0 1 := pathGraph_adj.mpr (Or.inl rfl)
  have h23 : G.Adj 2 3 := pathGraph_adj.mpr (Or.inl rfl)
  let M := G.subgraphOfAdj h01 ⊔ G.subgraphOfAdj h23
  have hM : M.IsMatching := (Subgraph.IsMatching.subgraphOfAdj h01).sup
    (Subgraph.IsMatching.subgraphOfAdj h23) (Set.disjoint_left.mpr fun x h1 h2 ↦ by
      have h1' := G.subgraphOfAdj_verts h01 ▸ Subgraph.support_subset_verts _ h1
      have h2' := G.subgraphOfAdj_verts h23 ▸ Subgraph.support_subset_verts _ h2
      rcases h1' with rfl | rfl <;> rcases h2' with h | h <;> cases h)
  have hcr : IsCrownDecomposition G (({0, 3} : Finset (Fin 4)) : Set (Fin 4))
      (({1, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
    simp only [coe_insert, coe_singleton]
    refine ⟨⟨0, by simp⟩, ⟨1, by simp⟩,
      by rw [Set.disjoint_left]; intro x hx; fin_cases x <;> simp at hx ⊢,
      fun u hu v hv _ hadj ↦ by fin_cases u <;> fin_cases v <;> simp_all [G, pathGraph_adj],
      fun c hc v hcv ↦ by fin_cases c <;> fin_cases v <;> simp_all [G, pathGraph_adj], M, hM,
      fun x hx ↦ hx.elim
        (fun h ↦ h ▸ Subgraph.Adj.snd_mem (Or.inl ((G.subgraphOfAdj_adj h01 0 1).mpr rfl)))
        (fun h ↦ h ▸ Subgraph.Adj.fst_mem (Or.inr ((G.subgraphOfAdj_adj h23 2 3).mpr rfl))),
      fun {u v} huv ↦ by rcases huv with h | h <;> rw [G.subgraphOfAdj_adj] at h <;>
        rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  have hvc := crown_vertexCoverNum_eq G hcr
  have hemp : (G.induce {v : Fin 4 | v ∉ ({0, 3} : Finset _) ∧
      v ∉ ({1, 2} : Finset _)}).vertexCoverNum = 0 := by
    rw [vertexCoverNum_eq_zero]; ext ⟨x, hx⟩; fin_cases x <;> simp at hx
  exact ⟨G, fun _ _ ↦ pathGraph_adj, by simpa using hcr, by rw [hvc, hemp, add_zero]; rfl⟩
/-- Sharpness witness for `nemhauserTrotter_halfIntegral_lpOpt` on `K₃`: constant `1/2` achieves
LP optimum `3/2 < 2 = vertexCoverNum`. -/
theorem nemhauserTrotter_triangle_witness :
    let G : SimpleGraph (Fin 3) := ⊤; let x : Fin 3 → ℚ := fun _ ↦ 1 / 2
    IsFractionalVertexCover G x ∧
      (∀ y : Fin 3 → ℚ, IsFractionalVertexCover G y → ∑ v, x v ≤ ∑ v, y v) ∧
      ∑ v, x v = 3 / 2 ∧ G.vertexCoverNum = 2 := by
  let G : SimpleGraph (Fin 3) := ⊤; let x : Fin 3 → ℚ := fun _ ↦ 1 / 2
  have hsumx : ∑ v : Fin 3, x v = 3 / 2 := by simp [x]; norm_num
  refine ⟨⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩, fun y hy ↦ by
    have := hy.2 (by decide : G.Adj 0 1); have := hy.2 (by decide : G.Adj 1 2)
    have := hy.2 (by decide : G.Adj 2 0); rw [hsumx, Fin.sum_univ_three]; linarith, hsumx,
    by rw [vertexCoverNum_top, ENat.card_eq_coe_fintype_card, Fintype.card_fin]; rfl⟩
/-- Persistence witness on `P₃`: `![0, 1, 0]` gives `V₁ = {1}`, `V₀ = {0, 2}`, and cover `{1}`. -/
theorem nemhauserTrotter_path3_persistence_witness :
    ∃ (G : SimpleGraph (Fin 3)) (x : Fin 3 → ℚ),
      (∀ u v, G.Adj u v ↔ u.1 + 1 = v.1 ∨ v.1 + 1 = u.1) ∧ IsFractionalVertexCover G x ∧
      (∀ y : Fin 3 → ℚ, IsFractionalVertexCover G y → ∑ v, x v ≤ ∑ v, y v) ∧
      (univ.filter fun v ↦ x v = 0) = {0, 2} ∧ (univ.filter fun v ↦ x v = 1) = {1} ∧
      G.IsVertexCover ({1} : Set (Fin 3)) ∧ G.vertexCoverNum = 1 := by
  let G := pathGraph 3; let x : Fin 3 → ℚ := ![0, 1, 0]
  have hS : G.IsVertexCover ({1} : Set (Fin 3)) :=
    fun {u v} huv ↦ by fin_cases u <;> fin_cases v <;> simp_all [G, pathGraph_adj]
  refine ⟨G, x, fun _ _ ↦ pathGraph_adj, ⟨fun v ↦ by fin_cases v <;> simp [x],
      fun {u v} huv ↦ by fin_cases u <;> fin_cases v <;> simp_all [G, pathGraph_adj, x]⟩,
    fun y hy ↦ by have := hy.2 (pathGraph_adj.mpr (Or.inl rfl) : G.Adj 0 1); have := hy.1 2
                  rw [Fin.sum_univ_three, Fin.sum_univ_three]; dsimp [x]; linarith,
    by ext v; fin_cases v <;> simp [x], by ext v; fin_cases v <;> simp [x], hS,
    le_antisymm (by simpa using hS.vertexCoverNum_le)
      (one_le_vc_of_adj (pathGraph_adj.mpr (Or.inl rfl) : G.Adj 0 1))⟩
end Witnesses
end Computability.MyhillKernelLamport
