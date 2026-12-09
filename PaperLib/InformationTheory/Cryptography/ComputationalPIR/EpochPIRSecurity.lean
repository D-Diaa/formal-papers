/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import CslibFrontier.Crypto.Computational.LWE.Module
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Foundations.Algebra.Negacyclic
public import PaperLib.InformationTheory.Cryptography.ComputationalPIR.EpochPIR
public import PaperLib.InformationTheory.Cryptography.RingLWE.CoeffExpansion
public import PaperLib.InformationTheory.Cryptography.RingLWE.InspiRING

import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# EpochPIR Security, Modular Composition, and Concrete Witnesses

Formalizes the security theorems, modular composition, and non-vacuity witnesses for EpochPIR
(Mahdavi–Patel–Seo–Yeo '26, ePrint 2026/3025) over `EpochPIR.lean`:

1. **§3.1 Adaptive Rotated-Secret Privacy (`epochPIR_rotatedSecrets_adaptive_privacy_le`)**
   (Theorem 3.2): for any `negacyclicRev`-invariant (in particular, coordinatewise
   sign-invariant i.i.d.) secret law on `Negacyclic (ZMod q) d` and any adaptive `d`-query
   column strategy choosing `j_k` given `(A, c_0, ..., c_{k-1})`, distinguishing two adaptive
   query sequences has advantage at most `2 * ModuleLWE.advantage` (rank `1`, `m` samples,
   zero `d`-factor loss).
2. **§3.4 Modular Composition Correctness (`epochPIR_compose_correct`)** (Theorem 3.8(a)):
   under `m ≤ m'`, `Odd Q`, `Q ≤ 2^(ℓ*b)`, `2^r ∣ q`, `p ∣ q'`, `Q % q' < p`, `B_η ≤ q' / p`,
   and `B_Col ≤ B_in`, `EpochPIR[Col, Row]` retrieves `D bStar lStar jStar` across all `d`
   queries in the epoch.
3. **§3.4 Adaptive Composition Privacy (`epochPIR_compose_adaptive_privacy_le`)**
   (Theorem 3.8(b), Def A.2 3-hybrid): reduces `Adv_EpochPIR` between two adaptive `d`-query
   epoch strategies to `rowOracleAdv + 2 * moduleLWEAdv_col + circAdv_expand`.
4. **End-to-End CMux Instantiation (`epochPIR_cmux_instantiation_correct_and_private`)** and
   **Concrete Non-Vacuity Witnesses** (`d = 4, d' = 8, B = 2, r = 1, q = 32, q' = 16, p = 2,
   Q = 65537`) verifying `mul_rotMatrix_row_eq_negacyclicRev`,
   `hintProduct_eq_bivariateNegacyclicMul` (+ `w = 2 ∣ 4` slice), `hintRounding_error_le`,
   `colSelect_phase_and_noise_le`, noisy `hintProduct_phase_and_noise_le`, and end-to-end
   `cmuxRowSelector` retrieval across all `4` epoch queries.

## References

* R. Akhavan Mahdavi, S. Patel, J. Y. Seo, and K. Yeo, *EpochPIR: Low Amortized Communication PIR
  at Near-Optimal Throughput*, Cryptology ePrint Archive 2026/3025
  (https://eprint.iacr.org/2026/3025).
* A. Henzinger, M. M. Hong, H. Corrigan-Gibbs, S. Meiklejohn, and V. Vaikuntanathan,
  *One Server for the Price of Two: Simple and Fast Single-Server Private Information Retrieval*,
  USENIX Security 2023, pp. 3889–3905.
* R. Akhavan Mahdavi, S. Patel, J. Y. Seo, and K. Yeo, *InsPIRe: Communication-Efficient PIR with
  Server-Side Preprocessing*, IEEE S&P 2026, pp. 1463–1482 (doi:10.1109/SP63933.2026.00061).
-/

public section

namespace PaperLib.InformationTheory.Cryptography.ComputationalPIR

open PaperLib.InformationTheory.Cryptography.RingLWE
open Cslib Cslib.Crypto Probability
open scoped BigOperators Matrix NNReal

/-! ## Section 1: §3.1 Rotated-Secrets Adaptive Privacy (Theorem 3.2) -/

/-- Secret-law invariance under the negacyclic coefficient reversal `negacyclicRev`:
holds automatically for uniform secrets and for coordinatewise sign-invariant i.i.d. laws. -/
@[expose] def NegacyclicRevInvariant {d q : ℕ}
    (secretLaw : PMF (Negacyclic (ZMod q) d)) : Prop :=
  secretLaw.map (fun s => negacyclicRev s.coeffs) = secretLaw

/-- Coordinatewise sign-invariance (`μ(-x) = μ(x)`) for a scalar coefficient distribution
over `ZMod q`. -/
@[expose] def SignInvariantCoeffLaw {q : ℕ} (μ : PMF (ZMod q)) : Prop :=
  μ.map Neg.neg = μ

/-- Uniform secrets on `Negacyclic (ZMod q) d` are `negacyclicRev`-invariant. -/
theorem negacyclicRevInvariant_uniform {d q : ℕ} [NeZero q] :
    NegacyclicRevInvariant (PMF.uniformOfFintype (Negacyclic (ZMod q) d)) :=
  Cslib.Probability.PMF.uniformOfFintype_map_equiv
    (Negacyclic.coeffsEquiv.trans (negacyclicRevEquiv (ZMod q) d))

/-- Coordinatewise sign-invariant i.i.d. coefficient laws induce a `negacyclicRev`-invariant
distribution on `Negacyclic (ZMod q) d`. -/
theorem negacyclicRevInvariant_of_signInvariant_pi {d q : ℕ} [NeZero q] (hd : d ≠ 0)
    {μ : PMF (ZMod q)} (hμ : SignInvariantCoeffLaw μ) :
    NegacyclicRevInvariant
      ((Cslib.Probability.PMF.pi fun _ : Fin d => μ).map Negacyclic.ofCoeffs) := by
  unfold NegacyclicRevInvariant
  rw [PMF.map_comp]
  let revFinFn : Fin d → Fin d := fun i =>
    if h : i.val = 0 then ⟨0, Nat.pos_of_ne_zero hd⟩
    else ⟨d - i.val, Nat.sub_lt (Nat.pos_of_ne_zero hd) (Nat.pos_of_ne_zero h)⟩
  have hrev_inv : Function.Involutive revFinFn := fun i => by
    ext; dsimp [revFinFn]
    have hi_lt := i.isLt
    by_cases h0 : i.val = 0
    · simp [h0]
    · have h1 : d - i.val ≠ 0 := by omega
      simp [h0, h1]; omega
  let revFin : Fin d ≃ Fin d := hrev_inv.toPerm revFinFn
  let flipSign : (i : Fin d) → ZMod q → ZMod q := fun i x =>
    if i.val = 0 then x else -x
  have hfac : (fun f : Fin d → ZMod q => negacyclicRev (Negacyclic.ofCoeffs f).coeffs) =
      Negacyclic.ofCoeffs ∘ (fun f i => flipSign i (f (revFin i))) := by
    funext f
    ext i
    dsimp only [Function.comp_def, flipSign, revFin, revFinFn, Function.Involutive.toPerm,
      Equiv.coe_fn_mk, Negacyclic.coeffs_ofCoeffs]
    rw [coeffs_negacyclicRev]
    by_cases h0 : i.val = 0
    · have hz : (⟨0, Nat.pos_of_ne_zero hd⟩ : Fin d) = i := Fin.ext h0.symm
      rw [dite_eq_left h0, ite_eq_left h0, dite_eq_left h0, hz]
    · rw [dite_eq_right h0, ite_eq_right h0, dite_eq_right h0]
  dsimp only [Function.comp_def]
  rw [show (fun f : Fin d → ZMod q => negacyclicRev (Negacyclic.ofCoeffs f).coeffs) =
      Negacyclic.ofCoeffs ∘ (fun f i => flipSign i (f (revFin i))) from hfac, ← PMF.map_comp]
  congr 1
  have hsplit : (fun f : Fin d → ZMod q => fun i => flipSign i (f (revFin i))) =
      (fun g : Fin d → ZMod q => fun i => flipSign i (g i)) ∘ (fun f i => f (revFin i)) :=
    rfl
  rw [hsplit, ← PMF.map_comp]
  have hperm : (Cslib.Probability.PMF.pi fun _ : Fin d => μ).map (fun f i => f (revFin i)) =
      Cslib.Probability.PMF.pi fun _ : Fin d => μ := by
    ext g
    rw [PMF.map_apply, tsum_eq_single (fun i => g (revFin i))]
    · have heq : g = fun i => g (revFin (revFin i)) := by
        funext i
        dsimp only [revFin, Function.Involutive.coe_toPerm]
        exact congrArg g (hrev_inv i).symm
      rw [ite_eq_left heq]
      simp only [Cslib.Probability.PMF.pi_apply]
      exact Equiv.prod_comp revFin (fun i => μ (g i))
    · intro f hf
      rw [ite_eq_right]
      intro hgf
      apply hf
      funext i
      have h1 := congrFun hgf (revFin i)
      dsimp only [revFin, Function.Involutive.coe_toPerm] at h1 ⊢
      rw [hrev_inv i] at h1
      exact h1.symm
  rw [hperm, ← Cslib.Probability.PMF.pi_map]
  refine congrArg Cslib.Probability.PMF.pi (funext fun i => ?_)
  dsimp only [flipSign]
  by_cases h0 : i.val = 0
  · simp only [h0, ↓reduceIte]
    exact PMF.map_id μ
  · simp only [h0, ↓reduceIte]
    exact hμ

/-- Equivalence splitting a prefix tuple of length `t + 1` into its first `t` coordinates and
its final coordinate via `Fin.init` / `Fin.snoc`. -/
private def finSnocEquiv (t : ℕ) (α : Type*) : (Fin t → α) × α ≃ (Fin (t + 1) → α) where
  toFun p := Fin.snoc p.1 p.2
  invFun f := (Fin.init f, f (Fin.last t))
  left_inv p := by
    rcases p with ⟨a, b⟩
    simp [Fin.init_snoc, Fin.snoc_last]
  right_inv f := Fin.snoc_init_self f

/-- Equivalence swapping the arguments of a two-argument function `(α → β → γ) ≃ (β → α → γ)`. -/
private def funSwapEquiv (α β γ : Type*) : (α → β → γ) ≃ (β → α → γ) where
  toFun f b a := f a b
  invFun g a b := g b a
  left_inv _ := rfl
  right_inv _ := rfl

private theorem bind_uniform_addRight {α γ : Type*} [AddCommGroup α] [Fintype α] [Nonempty α]
    (v : α) (F : α → PMF γ) :
    (PMF.uniformOfFintype α).bind (fun x => F (x + v)) = (PMF.uniformOfFintype α).bind F := by
  conv_lhs =>
    arg 1; rw [← Cslib.Probability.PMF.uniformOfFintype_map_equiv (Equiv.addRight (-v))]
  rw [PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun x => ?_)
  simp

private theorem bind_uniform_fin_succ {α γ : Type*} [Fintype α] [Nonempty α] (t : ℕ)
    (F : (Fin (t + 1) → α) → PMF γ) :
    (PMF.uniformOfFintype (Fin (t + 1) → α)).bind F =
      (PMF.uniformOfFintype (Fin t → α)).bind fun f =>
        (PMF.uniformOfFintype α).bind fun a => F (Fin.snoc f a) := by
  rw [← Cslib.Probability.PMF.uniformOfFintype_map_equiv (finSnocEquiv t α),
    ← Cslib.Probability.PMF.uniformOfFintype_prod, PMF.bind_map, PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun f => ?_)
  rw [PMF.bind_map]
  rfl

/-- Adaptive `t`-step prefix loop consuming column vectors `B_cols : Fin t → Fin m → ZMod q`
together with randomized auxiliary messages `Aux` (either `Unit` for pure `Col` or
`Row.Query` for full `EpochPIR[Col, Row]`). -/
@[expose] noncomputable def adaptivePrefixLoop {Aux State : Type} {m d q : ℕ} [NeZero q]
    (Δ : ZMod q)
    (stepJ : (k : Fin d) → State → Matrix (Fin m) (Fin d) (ZMod q) →
      (Fin k.val → (Fin m → ZMod q) × Aux) → Fin m)
    (sampleAux : (k : Fin d) → State → Matrix (Fin m) (Fin d) (ZMod q) →
      (Fin k.val → (Fin m → ZMod q) × Aux) → ProbComp Aux)
    (A : Matrix (Fin m) (Fin d) (ZMod q)) (st : State) :
    ∀ (t : ℕ), t ≤ d → (Fin t → Fin m → ZMod q) →
      ProbComp (Fin t → (Fin m → ZMod q) × Aux)
  | 0, _ => fun _ => return Fin.elim0
  | t + 1, ht => fun B_cols => do
      let pref ← adaptivePrefixLoop Δ stepJ sampleAux A st t (Nat.le_of_succ_le ht)
        (Fin.init B_cols)
      let j := stepJ ⟨t, ht⟩ st A pref
      let c : Fin m → ZMod q := B_cols (Fin.last t) + Δ • Pi.single j 1
      let a ← sampleAux ⟨t, ht⟩ st A pref
      return Fin.snoc pref (c, a)

/-- Idealized `t`-step prefix loop where every SimplePIR column query `c_k` is drawn freshly
and uniformly in `Fin m → ZMod q`, completely independent of `stepJ`. -/
@[expose] noncomputable def idealPrefixLoop {Aux State : Type} {m d q : ℕ} [NeZero q]
    (sampleAux : (k : Fin d) → State → Matrix (Fin m) (Fin d) (ZMod q) →
      (Fin k.val → (Fin m → ZMod q) × Aux) → ProbComp Aux)
    (A : Matrix (Fin m) (Fin d) (ZMod q)) (st : State) :
    ∀ (t : ℕ), t ≤ d → ProbComp (Fin t → (Fin m → ZMod q) × Aux)
  | 0, _ => return Fin.elim0
  | t + 1, ht => do
      let pref ← idealPrefixLoop sampleAux A st t (Nat.le_of_succ_le ht)
      let c ← ProbComp.uniform (Fin m → ZMod q)
      let a ← sampleAux ⟨t, ht⟩ st A pref
      return Fin.snoc pref (c, a)

private theorem eval_adaptivePrefixLoop_step {Aux State : Type} {m d q : ℕ} [NeZero q]
    (Δ : ZMod q)
    (stepJ : (k : Fin d) → State → Matrix (Fin m) (Fin d) (ZMod q) →
      (Fin k.val → (Fin m → ZMod q) × Aux) → Fin m)
    (sampleAux : (k : Fin d) → State → Matrix (Fin m) (Fin d) (ZMod q) →
      (Fin k.val → (Fin m → ZMod q) × Aux) → ProbComp Aux)
    (A : Matrix (Fin m) (Fin d) (ZMod q)) (st : State) (t : ℕ) (ht : t + 1 ≤ d)
    (ih : (PMF.uniformOfFintype (Fin t → Fin m → ZMod q)).bind
        (fun B_cols => ProbComp.eval
          (adaptivePrefixLoop Δ stepJ sampleAux A st t (Nat.le_of_succ_le ht) B_cols)) =
      ProbComp.eval (idealPrefixLoop sampleAux A st t (Nat.le_of_succ_le ht))) :
    (PMF.uniformOfFintype (Fin (t + 1) → Fin m → ZMod q)).bind
        (fun B_cols =>
          ProbComp.eval (adaptivePrefixLoop Δ stepJ sampleAux A st (t + 1) ht B_cols)) =
      ProbComp.eval (idealPrefixLoop sampleAux A st (t + 1) ht) := by
  rw [bind_uniform_fin_succ]
  simp only [adaptivePrefixLoop, idealPrefixLoop, ProbComp.eval_bind, ProbComp.eval_pure,
    Fin.init_snoc, Fin.snoc_last]
  trans ((PMF.uniformOfFintype (Fin t → Fin m → ZMod q)).bind fun B_0 =>
    (adaptivePrefixLoop Δ stepJ sampleAux A st t (Nat.le_of_succ_le ht) B_0).eval.bind
      fun pref => (PMF.uniformOfFintype (Fin m → ZMod q)).bind fun b_last =>
        (sampleAux ⟨t, ht⟩ st A pref).eval.bind fun a =>
          PMF.pure (Fin.snoc (α := fun _ => (Fin m → ZMod q) × Aux) pref
            (b_last + Δ • Pi.single (stepJ ⟨t, ht⟩ st A pref) 1, a)))
  · refine congrArg (PMF.bind _) (funext fun B_0 => ?_)
    exact PMF.bind_comm (PMF.uniformOfFintype (Fin m → ZMod q))
      (adaptivePrefixLoop Δ stepJ sampleAux A st t (Nat.le_of_succ_le ht) B_0).eval
      (fun b_last pref => (sampleAux ⟨t, ht⟩ st A pref).eval.bind fun a =>
        PMF.pure (Fin.snoc (α := fun _ => (Fin m → ZMod q) × Aux) pref
          (b_last + Δ • Pi.single (stepJ ⟨t, ht⟩ st A pref) 1, a)))
  rw [← PMF.bind_bind, ih]
  refine congrArg (PMF.bind _) (funext fun pref => ?_)
  rw [ProbComp.eval_uniform]
  have hadd := bind_uniform_addRight (α := Fin m → ZMod q)
    (γ := Fin (t + 1) → (Fin m → ZMod q) × Aux)
    (Δ • Pi.single (stepJ ⟨t, ht⟩ st A pref) (1 : ZMod q))
    (fun c => (sampleAux ⟨t, ht⟩ st A pref).eval.bind fun a =>
      PMF.pure (Fin.snoc (α := fun _ => (Fin m → ZMod q) × Aux) pref (c, a)))
  convert hadd

/-- **Core adaptive uniformity lemma**: when the `t` columns `B_cols : Fin t → Fin m → ZMod q`
are uniformly distributed, `adaptivePrefixLoop` matches `idealPrefixLoop` identically (for any
adaptive choice `stepJ` and any `ProbComp` auxiliary oracle `sampleAux`). -/
theorem eval_adaptivePrefixLoop_uniform {Aux State : Type} {m d q : ℕ} [NeZero q]
    (Δ : ZMod q)
    (stepJ : (k : Fin d) → State → Matrix (Fin m) (Fin d) (ZMod q) →
      (Fin k.val → (Fin m → ZMod q) × Aux) → Fin m)
    (sampleAux : (k : Fin d) → State → Matrix (Fin m) (Fin d) (ZMod q) →
      (Fin k.val → (Fin m → ZMod q) × Aux) → ProbComp Aux)
    (A : Matrix (Fin m) (Fin d) (ZMod q)) (st : State) :
    ∀ (t : ℕ) (ht : t ≤ d),
      (PMF.uniformOfFintype (Fin t → Fin m → ZMod q)).bind
          (fun B_cols => ProbComp.eval (adaptivePrefixLoop Δ stepJ sampleAux A st t ht B_cols)) =
        ProbComp.eval (idealPrefixLoop sampleAux A st t ht)
  | 0, _ => by
      simp only [adaptivePrefixLoop, idealPrefixLoop, ProbComp.eval_pure, PMF.bind_const]
  | t + 1, ht => eval_adaptivePrefixLoop_step Δ stepJ sampleAux A st t ht
      (eval_adaptivePrefixLoop_uniform Δ stepJ sampleAux A st t (Nat.le_of_succ_le ht))

/-- Specialization of `idealPrefixLoop` with `Aux = Unit`: projecting the first components
yields the uniform distribution `PMF.uniformOfFintype (Fin t → Fin m → ZMod q)`. -/
private theorem eval_idealPrefixLoop_unit {State : Type} {m d q : ℕ} [NeZero q]
    (A : Matrix (Fin m) (Fin d) (ZMod q)) (st : State) :
    ∀ (t : ℕ) (ht : t ≤ d),
      (ProbComp.eval (idealPrefixLoop
        (fun (_ : Fin d) _ _ _ => (pure () : ProbComp Unit)) A st t ht)).map
          (fun tr i => (tr i).1) =
        PMF.uniformOfFintype (Fin t → Fin m → ZMod q)
  | 0, _ => by
      ext x
      have hx : x = Fin.elim0 := Subsingleton.elim _ _
      subst hx
      simp [idealPrefixLoop, PMF.uniformOfFintype_apply,
        Subsingleton.elim _ (Fin.elim0 : Fin 0 → _)]
  | t + 1, ht => by
      have ih := eval_idealPrefixLoop_unit A st t (Nat.le_of_succ_le ht)
      rw [← PMF.bind_pure (PMF.uniformOfFintype (Fin (t + 1) → Fin m → ZMod q)),
        bind_uniform_fin_succ]
      simp only [idealPrefixLoop, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform]
      have hcomm :
          ((idealPrefixLoop (fun (_ : Fin d) _ _ _ => (pure () : ProbComp Unit)) A st t
            (Nat.le_of_succ_le ht)).eval.bind fun (pref : Fin t → (Fin m → ZMod q) × Unit) =>
              (PMF.uniformOfFintype (Fin m → ZMod q)).bind fun c =>
                (PMF.pure ()).bind fun u =>
                  PMF.pure (Fin.snoc pref (c, u))).map
            (fun (tr : Fin (t + 1) → (Fin m → ZMod q) × Unit) i => (tr i).1) =
          ((idealPrefixLoop (fun (_ : Fin d) _ _ _ => (pure () : ProbComp Unit)) A st t
            (Nat.le_of_succ_le ht)).eval.map
              (fun (tr : Fin t → (Fin m → ZMod q) × Unit) i => (tr i).1)).bind
                fun (pref_c : Fin t → Fin m → ZMod q) =>
                  (PMF.uniformOfFintype (Fin m → ZMod q)).bind fun c =>
                    PMF.pure (Fin.snoc pref_c c) := by
        rw [PMF.map_bind, PMF.bind_map]
        refine congrArg (PMF.bind _) (funext fun pref => ?_)
        rw [PMF.map_bind]
        refine congrArg (PMF.bind _) (funext fun c => ?_)
        simp only [PMF.pure_bind, PMF.map]
        refine congrArg PMF.pure ?_
        ext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Fin.snoc_castSucc]
      rw [hcomm, ih]

/-- Adaptive `d`-query column selection strategy: at query step `k : Fin d`, inspects the public
matrix `A` and prior SimplePIR column queries `(c_0, ..., c_{k-1})` and selects `j_k : Fin m`. -/
abbrev AdaptiveColStrategy (m d q : ℕ) :=
  (k : Fin d) → Matrix (Fin m) (Fin d) (ZMod q) → (Fin k.val → Fin m → ZMod q) → Fin m

/-- Clean `ProbComp` wrapper around `adaptivePrefixLoop` for `Aux = Unit`, producing the `d`
adaptive SimplePIR column queries `(c_0, ..., c_{d-1})`. -/
@[expose] noncomputable def colAdaptiveTranscriptComp {m d q : ℕ} [NeZero q]
    (Δ : ZMod q) (strat : AdaptiveColStrategy m d q)
    (A : Matrix (Fin m) (Fin d) (ZMod q)) (B : Fin m → Fin d → ZMod q) :
    ProbComp (Fin d → Fin m → ZMod q) := do
  let tr ← adaptivePrefixLoop Δ
    (fun (idx : Fin d) (_ : Unit) mat (tr : Fin idx.val → (Fin m → ZMod q) × Unit) =>
      strat idx mat (fun i => (tr i).1))
    (fun _ _ _ _ => pure ()) A () d le_rfl (fun j r => B r j)
  return fun i => (tr i).1

/-- When `B` is uniform in `Fin m → Fin d → ZMod q`, `colAdaptiveTranscriptComp Δ strat A B`
is uniformly distributed in `Fin d → Fin m → ZMod q`, independent of `strat`. -/
theorem eval_colAdaptiveTranscriptComp_uniform {m d q : ℕ} [NeZero q]
    (Δ : ZMod q) (strat : AdaptiveColStrategy m d q)
    (A : Matrix (Fin m) (Fin d) (ZMod q)) :
    (PMF.uniformOfFintype (Fin m → Fin d → ZMod q)).bind
        (fun B => ProbComp.eval (colAdaptiveTranscriptComp Δ strat A B)) =
      PMF.uniformOfFintype (Fin d → Fin m → ZMod q) := by
  let sw := funSwapEquiv (Fin m) (Fin d) (ZMod q)
  rw [← Cslib.Probability.PMF.uniformOfFintype_map_equiv sw.symm, PMF.bind_map]
  simp only [colAdaptiveTranscriptComp, ProbComp.eval_bind, ProbComp.eval_pure]
  let stepJ : (idx : Fin d) → Unit → Matrix (Fin m) (Fin d) (ZMod q) →
      (Fin idx.val → (Fin m → ZMod q) × Unit) → Fin m :=
    fun idx _ mat tr => strat idx mat (fun i => (tr i).1)
  let sampleAux : (idx : Fin d) → Unit → Matrix (Fin m) (Fin d) (ZMod q) →
      (Fin idx.val → (Fin m → ZMod q) × Unit) → ProbComp Unit := fun _ _ _ _ => pure ()
  have hcomp :
      (PMF.uniformOfFintype (Fin d → Fin m → ZMod q)).bind (fun B_cols =>
        (adaptivePrefixLoop Δ stepJ sampleAux A () d le_rfl
          (fun j r => sw.symm B_cols r j)).eval.bind (fun tr => PMF.pure (fun i => (tr i).1))) =
      ((PMF.uniformOfFintype (Fin d → Fin m → ZMod q)).bind (fun B_cols =>
        (adaptivePrefixLoop Δ stepJ sampleAux A () d le_rfl B_cols).eval)).map
          (fun tr i => (tr i).1) := by
    rw [PMF.map_bind]
    rfl
  dsimp only [Function.comp_def]
  rw [hcomp, eval_adaptivePrefixLoop_uniform, eval_idealPrefixLoop_unit]

/-- The real adaptive `d`-query column experiment using rotated secrets `epochSecret hd s k`
(`(A *ᵥ epochSecret hd s k) r + E r k + Δ • u_{j_k}`). -/
@[expose] noncomputable def colAdaptiveRealGame {m d q : ℕ} [NeZero q] (hd : d ≠ 0)
    (Δ : ZMod q) (secretLaw : PMF (Negacyclic (ZMod q) d))
    (errorLaw : PMF (Fin m → Fin d → ZMod q))
    (strat : AdaptiveColStrategy m d q)
    (D : Matrix (Fin m) (Fin d) (ZMod q) → (Fin d → Fin m → ZMod q) → ProbComp Bool) : Game := do
  let s ← secretLaw
  let A ← PMF.uniformOfFintype (Matrix (Fin m) (Fin d) (ZMod q))
  let E ← errorLaw
  let B : Fin m → Fin d → ZMod q := fun r k => (A *ᵥ epochSecret hd s k) r + E r k
  let c ← ProbComp.eval (colAdaptiveTranscriptComp Δ strat A B)
  ProbComp.eval (D A c)

/-- Idealized uniform column transcript game (independent of the column query strategy). -/
@[expose] noncomputable def colAdaptiveIdealGame {m d q : ℕ} [NeZero q]
    (D : Matrix (Fin m) (Fin d) (ZMod q) → (Fin d → Fin m → ZMod q) → ProbComp Bool) : Game := do
  let A ← PMF.uniformOfFintype (Matrix (Fin m) (Fin d) (ZMod q))
  let c ← PMF.uniformOfFintype (Fin d → Fin m → ZMod q)
  ProbComp.eval (D A c)

/-- Equivalence between rank-1 `ModuleLWE` public matrices `Matrix (Fin m) (Fin 1) (Fin d → ZMod q)`
and raw matrices `Matrix (Fin m) (Fin d) (ZMod q)`. -/
@[expose] def rankOneMatEquiv (m d q : ℕ) :
    Matrix (Fin m) (Fin 1) (Fin d → ZMod q) ≃ Matrix (Fin m) (Fin d) (ZMod q) where
  toFun A := Matrix.of fun r k => A r 0 k
  invFun A := Matrix.of fun r _ => A r
  left_inv A := Matrix.ext fun r i => by fin_cases i; rfl
  right_inv _ := rfl

/-- The rank-1 `ModuleLWE` distinguisher reducing an adaptive `d`-query column sequence `strat`
to rank-1 `m`-sample `ModuleLWE`. -/
@[expose] noncomputable def colAdaptiveLWEDist {m d q : ℕ} [NeZero q]
    (Δ : ZMod q) (strat : AdaptiveColStrategy m d q)
    (D : Matrix (Fin m) (Fin d) (ZMod q) → (Fin d → Fin m → ZMod q) → ProbComp Bool) :
    Matrix (Fin m) (Fin 1) (Fin d → ZMod q) → (Fin m → Fin d → ZMod q) → ProbComp Bool :=
  fun A_mlwe B => do
    let A := rankOneMatEquiv m d q A_mlwe
    let c ← colAdaptiveTranscriptComp Δ strat A B
    D A c

private theorem colAdaptiveRealGame_eq_moduleLWE {m d q : ℕ} [NeZero q] (hd : d ≠ 0)
    (Δ : ZMod q) {secretLaw : PMF (Negacyclic (ZMod q) d)}
    (hrev : NegacyclicRevInvariant secretLaw)
    (errorLaw : PMF (Fin m → Fin d → ZMod q))
    (strat : AdaptiveColStrategy m d q)
    (D : Matrix (Fin m) (Fin d) (ZMod q) → (Fin d → Fin m → ZMod q) → ProbComp Bool) :
    colAdaptiveRealGame hd Δ secretLaw errorLaw strat D =
      ModuleLWE.realGame (secretLaw.map fun s _ => s.coeffs) errorLaw
        (colAdaptiveLWEDist Δ strat D) := by
  have hrev_coeff : (secretLaw.map fun s : Negacyclic (ZMod q) d => fun _ : Fin 1 => s.coeffs) =
      secretLaw.map fun s => fun _ : Fin 1 => (negacyclicRev s.coeffs).coeffs := by
    conv_lhs => rw [← hrev]
    rw [PMF.map_comp]
    rfl
  rw [hrev_coeff]
  unfold colAdaptiveRealGame ModuleLWE.realGame
  simp only [ModuleLWE.eval_realExperiment, PMF.map, PMF.bind_bind,
    colAdaptiveLWEDist, ProbComp.eval_bind, PMF.monad_bind_eq_bind, Function.comp_def,
    PMF.pure_bind]
  refine congrArg (PMF.bind _) (funext fun s => ?_)
  rw [PMF.bind_comm (PMF.uniformOfFintype (Matrix (Fin m) (Fin d) (ZMod q))) errorLaw]
  refine congrArg (PMF.bind _) (funext fun E => ?_)
  rw [← Cslib.Probability.PMF.uniformOfFintype_map_equiv (rankOneMatEquiv m d q), PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun A_mlwe => ?_)
  have hB : (fun r k =>
      ((rankOneMatEquiv m d q A_mlwe) *ᵥ epochSecret hd s k) r + E r k) =
      ModuleLWE.sample A_mlwe (fun _ => (negacyclicRev s.coeffs).coeffs) E := by
    funext r k
    rw [mulVec_epochSecret_eq_negacyclicRev, Negacyclic.coeffs_mul, Negacyclic.coeffs_ofCoeffs]
    simp only [ModuleLWE.sample, moduleSISMap, Pi.add_apply, rankOneMatEquiv]
    rw [Fin.sum_univ_one]
    rfl
  dsimp only [Function.comp_def]
  rw [hB]

private theorem colAdaptiveIdealGame_eq_moduleLWE {m d q : ℕ} [NeZero q]
    (Δ : ZMod q) (strat : AdaptiveColStrategy m d q)
    (D : Matrix (Fin m) (Fin d) (ZMod q) → (Fin d → Fin m → ZMod q) → ProbComp Bool) :
    colAdaptiveIdealGame D =
      ModuleLWE.randomGame (colAdaptiveLWEDist Δ strat D) := by
  unfold colAdaptiveIdealGame ModuleLWE.randomGame
  simp only [ModuleLWE.eval_randomExperiment, colAdaptiveLWEDist, ProbComp.eval_bind,
    PMF.monad_bind_eq_bind]
  rw [← Cslib.Probability.PMF.uniformOfFintype_map_equiv (rankOneMatEquiv m d q), PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun A_mlwe => ?_)
  dsimp only [Function.comp_def]
  rw [← eval_colAdaptiveTranscriptComp_uniform Δ strat (rankOneMatEquiv m d q A_mlwe),
    PMF.bind_bind]

/-- **EpochPIR Theorem 3.2 (`epochPIR_rotatedSecrets_adaptive_privacy_le`)**:
for any `negacyclicRev`-invariant secret law on `Negacyclic (ZMod q) d`, any error law on
`Fin m → Fin d → ZMod q`, and any two adaptive `d`-query column strategies `strat₀, strat₁`,
no distinguisher `D` achieves distinguishing advantage exceeding `2 * ModuleLWE.advantage`
for rank-`1`, `m`-sample `ModuleLWE` (zero `d`-factor security loss!). -/
theorem epochPIR_rotatedSecrets_adaptive_privacy_le {m d q : ℕ} [NeZero q] (hd : d ≠ 0)
    (Δ : ZMod q) {secretLaw : PMF (Negacyclic (ZMod q) d)}
    (hrev : NegacyclicRevInvariant secretLaw)
    (errorLaw : PMF (Fin m → Fin d → ZMod q))
    (strat₀ strat₁ : AdaptiveColStrategy m d q)
    (D : Matrix (Fin m) (Fin d) (ZMod q) → (Fin d → Fin m → ZMod q) → ProbComp Bool) :
    ∃ D_lwe : Matrix (Fin m) (Fin 1) (Fin d → ZMod q) → (Fin m → Fin d → ZMod q) → ProbComp Bool,
      Game.advantage
          (colAdaptiveRealGame hd Δ secretLaw errorLaw strat₀ D)
          (colAdaptiveRealGame hd Δ secretLaw errorLaw strat₁ D) ≤
        2 * ModuleLWE.advantage (secretLaw.map fun s _ => s.coeffs) errorLaw D_lwe := by
  let D0 := colAdaptiveLWEDist Δ strat₀ D
  let D1 := colAdaptiveLWEDist Δ strat₁ D
  let secCoeff := secretLaw.map fun s : Negacyclic (ZMod q) d => fun _ : Fin 1 => s.coeffs
  have h0 : Game.advantage (colAdaptiveRealGame hd Δ secretLaw errorLaw strat₀ D)
      (colAdaptiveIdealGame D) = ModuleLWE.advantage secCoeff errorLaw D0 := by
    rw [colAdaptiveRealGame_eq_moduleLWE hd Δ hrev, colAdaptiveIdealGame_eq_moduleLWE Δ strat₀]
    rfl
  have h1 : Game.advantage (colAdaptiveIdealGame D)
      (colAdaptiveRealGame hd Δ secretLaw errorLaw strat₁ D) =
      ModuleLWE.advantage secCoeff errorLaw D1 := by
    rw [Game.advantage_comm, colAdaptiveRealGame_eq_moduleLWE hd Δ hrev,
      colAdaptiveIdealGame_eq_moduleLWE Δ strat₁]
    rfl
  have htri : Game.advantage
      (colAdaptiveRealGame hd Δ secretLaw errorLaw strat₀ D)
      (colAdaptiveRealGame hd Δ secretLaw errorLaw strat₁ D) ≤
      ModuleLWE.advantage secCoeff errorLaw D0 + ModuleLWE.advantage secCoeff errorLaw D1 := by
    calc Game.advantage _ _
        ≤ Game.advantage _ (colAdaptiveIdealGame D) +
            Game.advantage (colAdaptiveIdealGame D) _ := Game.advantage_triangle _ _ _
      _ = _ := by rw [h0, h1]
  by_cases hle : ModuleLWE.advantage secCoeff errorLaw D0 ≤
      ModuleLWE.advantage secCoeff errorLaw D1
  · exact ⟨D1, htri.trans (by
      dsimp only [secCoeff] at htri hle ⊢; rw [two_mul]; gcongr)⟩
  · have hle' := le_of_not_ge hle
    exact ⟨D0, htri.trans (by
      dsimp only [secCoeff] at htri hle' ⊢; rw [two_mul]; gcongr)⟩

/-- Specialization of Theorem 3.2 to coordinatewise sign-invariant i.i.d. secret laws on
`Negacyclic (ZMod q) d`. -/
theorem epochPIR_rotatedSecrets_adaptive_privacy_le_of_signInvariant {m d q : ℕ} [NeZero q]
    (hd : d ≠ 0) (Δ : ZMod q) {μ : PMF (ZMod q)} (hμ : SignInvariantCoeffLaw μ)
    (errorLaw : PMF (Fin m → Fin d → ZMod q))
    (strat₀ strat₁ : AdaptiveColStrategy m d q)
    (D : Matrix (Fin m) (Fin d) (ZMod q) → (Fin d → Fin m → ZMod q) → ProbComp Bool) :
    let secretLaw := (Cslib.Probability.PMF.pi fun _ : Fin d => μ).map Negacyclic.ofCoeffs
    ∃ D_lwe : Matrix (Fin m) (Fin 1) (Fin d → ZMod q) → (Fin m → Fin d → ZMod q) → ProbComp Bool,
      Game.advantage
          (colAdaptiveRealGame hd Δ secretLaw errorLaw strat₀ D)
          (colAdaptiveRealGame hd Δ secretLaw errorLaw strat₁ D) ≤
        2 * ModuleLWE.advantage (secretLaw.map fun s _ => s.coeffs) errorLaw D_lwe :=
  epochPIR_rotatedSecrets_adaptive_privacy_le hd Δ
    (negacyclicRevInvariant_of_signInvariant_pi hd hμ) errorLaw strat₀ strat₁ D

/-! ## Section 2: §3.4 Modular Composition Correctness (`Theorem 3.8(a)`) -/

/-- **EpochPIR Theorem 3.8(a) (`epochPIR_compose_correct`)**:
composes `aclsExpand` (`E1`), `hintProduct` (§3.2), `roundHint`/`roundAns` (§3.3),
`colSelect` (§3.3), and any pluggable `RowSelector` satisfying `Row.CorrectWithNoiseBound B_in`.
Whenever the total `Col` noise `colSelectNoiseBound q' Q B_η B_W` is at most `B_in`, every
supported key and query across all `k : Fin d` epoch queries retrieves `D bStar lStar jStar`
exactly. -/
theorem epochPIR_compose_correct
    {m m' v Q q r p b_dec ℓ B_ksk B_0 B_s B_De B_in : ℕ}
    (hm : m ≤ m') [NeZero Q] [NeZero q] [NeZero p]
    (hQ_odd : Odd Q) (hQ_dec : Q ≤ 2 ^ (ℓ * b_dec))
    (hr_dvd : 2 ^ r ∣ q)
    (hp2 : 2 ≤ p) (hp_dvd : p ∣ q / 2 ^ r)
    [NeZero (q / 2 ^ r)]
    (hQ_rem : Q % (q / 2 ^ r) < p)
    (Row : RowSelector (2 ^ m') Q p (2 ^ v))
    (hRow : Row.CorrectWithNoiseBound B_in)
    (sk_row : Row.SecretKey) (ek_row : Row.EvalKey)
    (hsk : (sk_row, ek_row) ∈ (ProbComp.eval Row.keyGen).support)
    (s_int : Negacyclic ℤ (2 ^ m))
    (hs_bd : ∀ j : Fin (2 ^ m), |s_int.coeffs j| ≤ B_s)
    (s_pad : Negacyclic (ZMod (q / 2 ^ r)) (2 ^ m'))
    (hs_supp : ∀ i : Fin (2 ^ m'), 2 ^ m ≤ i.val → s_pad.coeffs i = 0)
    (hs_match : ∀ j : Fin (2 ^ m),
      ((castPoly (q := Q) (bfvPlainLift s_pad)).coeffs (Fin.castLE (Nat.pow_le_pow_right
        (by decide) hm) j) : ZMod Q) = (s_int.coeffs j : ZMod Q))
    (ksks : ACLSExpandKey m m' Q ℓ)
    (hksk : IsACLSExpandKey hm b_dec (Row.rlweSecret sk_row) ksks B_ksk)
    (ct_s : RLWECt (2 ^ m') Q) (e_0 : Negacyclic ℤ (2 ^ m'))
    (hct_s : rlwePhase (Row.rlweSecret sk_row) ct_s =
      aclsQueryScale (q / 2 ^ r) Q m • castPoly (q := Q) (bfvPlainLift s_pad) + castPoly e_0)
    (he0 : ∀ i : Fin (2 ^ m'), |e_0.coeffs i| ≤ B_0)
    (D : Fin (2 ^ v) → Fin (2 ^ m') → Fin (2 ^ m) → ZMod p)
    (H : Fin (2 ^ v) → Fin (2 ^ m') → Fin (2 ^ m) → ZMod q)
    (k : Fin (2 ^ m)) (bStar : Fin (2 ^ v)) (lStar : Fin (2 ^ m')) (jStar : Fin (2 ^ m))
    (e_k : Fin (2 ^ m) → ℤ)
    (he_De : ∀ (b : Fin (2 ^ v)) (i : Fin (2 ^ m')),
      |∑ t : Fin (2 ^ m), ((D b i t).val : ℤ) * e_k t| ≤ B_De)
    (hη_le : hintRoundingNoiseBound r B_De (∑ t : Fin (2 ^ m), (s_int.coeffs t).natAbs) ≤
      (q / 2 ^ r) / p)
    (hB_in : colSelectNoiseBound (q / 2 ^ r) Q
      (hintRoundingNoiseBound r B_De (∑ t : Fin (2 ^ m), (s_int.coeffs t).natAbs))
      (hintProductNoiseBound (2 ^ m) (2 ^ m') (q / 2 ^ r) Q B_s
        (2 ^ m * B_0 + (2 ^ m - 1) * (ℓ * 2 ^ m' * 2 ^ b_dec * B_ksk))) ≤ B_in)
    (q_row : Row.Query)
    (hq_row : q_row ∈ (ProbComp.eval (Row.query sk_row ek_row (bStar, lStar))).support) :
    let hd := two_pow_ne_zero m
    let H' := roundHint r q H
    let K := aclsExpand hm b_dec ksks ct_s
    let W := fun b : Fin (2 ^ v) => hintProduct hd K H' b k
    let ans : Fin (2 ^ v) → Fin (2 ^ m') → ZMod q := fun b i =>
      H b i ⬝ᵥ epochSecret hd (castPoly (q := q) s_int) k +
        ∑ t : Fin (2 ^ m), ((D b i t).val : ZMod q) * (e_k t : ZMod q) +
        ((q / p : ℕ) : ZMod q) * ((D b i jStar).val : ZMod q)
    let ans' := roundAns r q ans
    let C := fun b : Fin (2 ^ v) => colSelect (ans' b) (W b)
    Row.decode sk_row (bStar, lStar) (Row.select ek_row q_row C) = D bStar lStar jStar := by
  dsimp only
  let q' := q / 2 ^ r
  have hd : 2 ^ m ≠ 0 := two_pow_ne_zero m
  have hd' : 2 ^ m' ≠ 0 := two_pow_ne_zero m'
  let B_ϵ := 2 ^ m * B_0 + (2 ^ m - 1) * (ℓ * 2 ^ m' * 2 ^ b_dec * B_ksk)
  let B_W := hintProductNoiseBound (2 ^ m) (2 ^ m') q' Q B_s B_ϵ
  let B_η := hintRoundingNoiseBound r B_De (∑ t : Fin (2 ^ m), (s_int.coeffs t).natAbs)
  have hs_cast_supp : ∀ i : Fin (2 ^ m'), 2 ^ m ≤ i.val →
      (castPoly (q := Q) (bfvPlainLift s_pad)).coeffs i = 0 := fun i hi => by
    simp only [coeffs_castPoly, coeffs_bfvPlainLift, hs_supp i hi, ZMod.val_zero,
      Nat.cast_zero, Int.cast_zero]
  have hK_ex : ∀ j : Fin (2 ^ m), ∃ ϵ_j : Negacyclic ℤ (2 ^ m'),
      rlwePhase (Row.rlweSecret sk_row) (aclsExpand hm b_dec ksks ct_s j) =
        (bfvDelta Q q' : ZMod Q) •
          algebraMap (ZMod Q) (Negacyclic (ZMod Q) (2 ^ m')) (s_int.coeffs j : ZMod Q) +
          castPoly ϵ_j ∧
      ∀ i : Fin (2 ^ m'), |ϵ_j.coeffs i| ≤ B_ϵ := fun j => by
    obtain ⟨ϵ_j, hph, hbd⟩ := aclsExpand_phase_and_noise_le (m := m) (m' := m') (q := q') (Q := Q)
      (ℓ := ℓ) (B_u := 2 ^ b_dec) (B_ksk := B_ksk) (B_0 := B_0) hm hQ_odd b_dec hQ_dec le_rfl
      (Row.rlweSecret sk_row) ksks hksk ct_s (castPoly (q := Q) (bfvPlainLift s_pad)) e_0
      hs_cast_supp hct_s he0 j
    refine ⟨ϵ_j, ?_, by simpa [B_ϵ] using hbd⟩
    rw [hph, hs_match j]
  choose ϵ hK_ph hK_bd using hK_ex
  have hW_ex : ∀ b : Fin (2 ^ v), ∃ ϵ_W : Negacyclic ℤ (2 ^ m'),
      rlwePhase (Row.rlweSecret sk_row) (hintProduct hd (aclsExpand hm b_dec ksks ct_s)
        (roundHint r q H) b k) =
        (bfvDelta Q q' : ZMod Q) • castPoly (q := Q) (bfvPlainLift (Negacyclic.ofCoeffs fun i =>
          roundHint r q H b i ⬝ᵥ epochSecret hd (castPoly (q := q') s_int) k)) +
          castPoly ϵ_W ∧
      ∀ i : Fin (2 ^ m'), |ϵ_W.coeffs i| ≤ B_W := fun b =>
    hintProduct_phase_and_noise_le hd hd' (Row.rlweSecret sk_row) s_int hs_bd
      (aclsExpand hm b_dec ksks ct_s) ϵ hK_ph hK_bd (roundHint r q H) b k
  choose ϵ_W hW_ph hW_bd using hW_ex
  obtain ⟨η, hη_mod, _, hη_bd⟩ := hintRounding_error_le hd hr_dvd hp_dvd s_int D H e_k he_De jStar k
  have hC_ex : ∀ b : Fin (2 ^ v), ∃ e_Col : Negacyclic ℤ (2 ^ m'),
      rlwePhase (Row.rlweSecret sk_row) (colSelect (roundAns r q (fun b i =>
        H b i ⬝ᵥ epochSecret hd (castPoly (q := q) s_int) k +
          ∑ t : Fin (2 ^ m), ((D b i t).val : ZMod q) * (e_k t : ZMod q) +
          ((q / p : ℕ) : ZMod q) * ((D b i jStar).val : ZMod q)) b)
        (hintProduct hd (aclsExpand hm b_dec ksks ct_s) (roundHint r q H) b k)) =
        (bfvDelta Q p : ZMod Q) • castPoly (q := Q) (bfvPlainLift (Negacyclic.ofCoeffs
          (fun i => D b i jStar))) + castPoly e_Col ∧
      ∀ i : Fin (2 ^ m'), |e_Col.coeffs i| ≤ B_in := fun b => by
    obtain ⟨e_Col, hph, hbd⟩ := colSelect_phase_and_noise_le (q' := q') hp2 hp_dvd hQ_rem
      (Row.rlweSecret sk_row)
      (hintProduct hd (aclsExpand hm b_dec ksks ct_s) (roundHint r q H) b k)
      (fun i => roundHint r q H b i ⬝ᵥ epochSecret hd (castPoly (q := q') s_int) k)
      (ϵ_W b) (hW_ph b) (hW_bd b) _ (fun i => D b i jStar) (η b)
      (fun i => hη_mod b i) (hη_bd b) hη_le
    exact ⟨e_Col, hph, fun i => (hbd i).trans (Int.ofNat_le.mpr hB_in)⟩
  choose e_Col hC_ph hC_bd using hC_ex
  have hres := hRow sk_row ek_row hsk bStar lStar q_row hq_row
    (fun b => Negacyclic.ofCoeffs (fun i => D b i jStar)) _ e_Col hC_ph hC_bd
  simpa using hres

/-! ## Section 3: §3.4 Adaptive Composition Privacy (`Theorem 3.8(b)`, Def A.2) -/

/-- Adaptive `EpochPIR` query strategy choosing both the row index `(bStar, lStar)` and the
column index `jStar` at each step `k : Fin d`, given public keys `(ek_row, ksks, ct_s, A)` and
all prior `(c_0, rq_0), ..., (c_{k-1}, rq_{k-1})`. -/
structure EpochPIRAdaptiveStrategy (d' Q p q m_col d B : ℕ)
    (Row : RowSelector d' Q p B) (m m' ℓ : ℕ) where
  /-- Select `(bStar, lStar)` and `jStar` at step `k`. -/
  choose : (k : Fin d) →
    (Row.EvalKey × ACLSExpandKey m m' Q ℓ × RLWECt d' Q × Matrix (Fin m_col) (Fin d) (ZMod q)) →
    (Fin k.val → (Fin m_col → ZMod q) × Row.Query) →
    (Fin B × Fin d') × Fin m_col

/-- Prefix loop running `Row.query` sequentially given fixed column queries
`cs_t : Fin t → Fin m_col → ZMod q`. -/
@[expose] noncomputable def rowQueryPrefixLoop {d' Q p B m_col q d : ℕ}
    (Row : RowSelector d' Q p B) (sk : Row.SecretKey) (ek : Row.EvalKey)
    (chooseRow : (k : Fin d) → Row.EvalKey →
      (Fin k.val → (Fin m_col → ZMod q) × Row.Query) → Fin B × Fin d') :
    ∀ (t : ℕ), t ≤ d → (Fin t → Fin m_col → ZMod q) → ProbComp (Fin t → Row.Query)
  | 0, _ => fun _ => return Fin.elim0
  | t + 1, ht => fun cs_t => do
      let rqs ← rowQueryPrefixLoop Row sk ek chooseRow t (Nat.le_of_succ_le ht) (Fin.init cs_t)
      let cs0 := Fin.init cs_t
      let pref : Fin t → (Fin m_col → ZMod q) × Row.Query := fun i => (cs0 i, rqs i)
      let rq ← Row.query sk ek (chooseRow ⟨t, ht⟩ ek pref)
      return Fin.snoc rqs rq

/-- Equivalence between `idealPrefixLoop` with `Row.query` and sampling uniform columns `cs`
alongside `rowQueryPrefixLoop`. -/
private theorem eval_idealPrefixLoop_eq_rowQueryPrefixLoop
    {d' Q p B m_col q d : ℕ} [NeZero q]
    (Row : RowSelector d' Q p B) (sk : Row.SecretKey) (ek : Row.EvalKey)
    (PubSt : Type) (pubSt : PubSt) (A : Matrix (Fin m_col) (Fin d) (ZMod q))
    (chooseRow : (k : Fin d) → Row.EvalKey →
      (Fin k.val → (Fin m_col → ZMod q) × Row.Query) → Fin B × Fin d') :
    ∀ (t : ℕ) (ht : t ≤ d),
      ProbComp.eval (idealPrefixLoop (m := m_col) (d := d) (q := q)
        (fun k _ _ pref => Row.query sk ek (chooseRow k ek pref)) A pubSt t ht) =
      (PMF.uniformOfFintype (Fin t → Fin m_col → ZMod q)).bind fun cs_t =>
        (ProbComp.eval (rowQueryPrefixLoop Row sk ek chooseRow t ht cs_t)).map
          fun rqs i => (cs_t i, rqs i)
  | 0, _ => by
      ext x
      have hx : x = Fin.elim0 := Subsingleton.elim _ _
      subst hx
      simp [idealPrefixLoop, rowQueryPrefixLoop, PMF.map, PMF.pure_bind,
        Subsingleton.elim _ (Fin.elim0 : Fin 0 → _)]
  | t + 1, ht => by
      have ih := eval_idealPrefixLoop_eq_rowQueryPrefixLoop Row sk ek PubSt pubSt A chooseRow
        t (Nat.le_of_succ_le ht)
      rw [bind_uniform_fin_succ]
      simp only [idealPrefixLoop, rowQueryPrefixLoop, ProbComp.eval_bind, ProbComp.eval_pure,
        Fin.init_snoc]
      let G : (Fin t → Fin m_col → ZMod q) → (Fin m_col → ZMod q) → (Fin t → Row.Query) →
          PMF (Fin (t + 1) → (Fin m_col → ZMod q) × Row.Query) := fun cs0 c_last rqs =>
        (Row.query sk ek (chooseRow ⟨t, ht⟩ ek fun i => (cs0 i, rqs i))).eval.bind fun rq =>
          PMF.pure fun i =>
            (Fin.snoc (α := fun _ => Fin m_col → ZMod q) cs0 c_last i,
              Fin.snoc (α := fun _ => Row.Query) rqs rq i)
      have hswap : ∀ cs0 : Fin t → Fin m_col → ZMod q,
          (PMF.uniformOfFintype (Fin m_col → ZMod q)).bind (fun c_last =>
            (rowQueryPrefixLoop Row sk ek chooseRow t (Nat.le_of_succ_le ht) cs0).eval.bind
              (G cs0 c_last)) =
          (rowQueryPrefixLoop Row sk ek chooseRow t (Nat.le_of_succ_le ht) cs0).eval.bind
            (fun rqs =>
              (PMF.uniformOfFintype (Fin m_col → ZMod q)).bind fun c_last => G cs0 c_last rqs) :=
        fun cs0 => PMF.bind_comm _ _ (G cs0)
      dsimp only [G] at hswap
      have hmap_lhs : ∀ (cs0 : Fin t → Fin m_col → ZMod q) (c_last : Fin m_col → ZMod q),
          ((rowQueryPrefixLoop Row sk ek chooseRow t (Nat.le_of_succ_le ht) cs0).eval.bind
            fun rqs => (Row.query sk ek (chooseRow ⟨t, ht⟩ ek fun i => (cs0 i, rqs i))).eval.bind
              fun rq => PMF.pure (Fin.snoc (α := fun _ => Row.Query) rqs rq)).map
            (fun (rqs' : Fin (t + 1) → Row.Query) i =>
              (Fin.snoc (α := fun _ => Fin m_col → ZMod q) cs0 c_last i, rqs' i)) =
          (rowQueryPrefixLoop Row sk ek chooseRow t (Nat.le_of_succ_le ht) cs0).eval.bind
            fun rqs => (Row.query sk ek (chooseRow ⟨t, ht⟩ ek fun i => (cs0 i, rqs i))).eval.bind
              fun rq => PMF.pure (fun i =>
                (Fin.snoc (α := fun _ => Fin m_col → ZMod q) cs0 c_last i,
                  Fin.snoc (α := fun _ => Row.Query) rqs rq i)) := by
        intro cs0 c_last
        rw [PMF.map_bind]
        refine congrArg (PMF.bind _) (funext fun rqs => ?_)
        rw [PMF.map_bind]
        refine congrArg (PMF.bind _) (funext fun rq => ?_)
        rw [PMF.map, PMF.pure_bind]
        rfl
      simp_rw [hmap_lhs, hswap]
      have hmap_pref :
          ((PMF.uniformOfFintype (Fin t → Fin m_col → ZMod q)).bind fun cs0 =>
            (rowQueryPrefixLoop Row sk ek chooseRow t (Nat.le_of_succ_le ht) cs0).eval.bind
              fun rqs =>
                (PMF.uniformOfFintype (Fin m_col → ZMod q)).bind fun c_last =>
                  (Row.query sk ek (chooseRow ⟨t, ht⟩ ek fun i => (cs0 i, rqs i))).eval.bind
                    fun rq =>
                      PMF.pure (fun i =>
                        (Fin.snoc (α := fun _ => Fin m_col → ZMod q) cs0 c_last i,
                          Fin.snoc (α := fun _ => Row.Query) rqs rq i))) =
          ((PMF.uniformOfFintype (Fin t → Fin m_col → ZMod q)).bind fun cs0 =>
            (rowQueryPrefixLoop Row sk ek chooseRow t (Nat.le_of_succ_le ht) cs0).eval.map
              fun rqs i => (cs0 i, rqs i)).bind fun pref =>
                (PMF.uniformOfFintype (Fin m_col → ZMod q)).bind fun c_last =>
                  (Row.query sk ek (chooseRow ⟨t, ht⟩ ek pref)).eval.bind fun rq =>
                    PMF.pure (Fin.snoc (α := fun _ => (Fin m_col → ZMod q) × Row.Query)
                      pref (c_last, rq)) := by
        rw [PMF.bind_bind]
        refine congrArg (PMF.bind _) (funext fun cs0 => ?_)
        rw [PMF.map, PMF.bind_bind]
        refine congrArg (PMF.bind _) (funext fun rqs => ?_)
        dsimp only [Function.comp_def]
        rw [PMF.pure_bind]
        refine congrArg (PMF.bind _) (funext fun c_last =>
          congrArg (PMF.bind _) (funext fun rq => congrArg PMF.pure ?_))
        ext i <;> refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Fin.snoc_castSucc]
      rw [hmap_pref, ← ih]
      simp only [ProbComp.eval_uniform]

/-- Adaptive `RowSelector` oracle-privacy game (Def 3.7 / Def A.2): given `ek`, public context
`(ksks, ct_s, A, c_0..c_{d-1})`, and oracle access to `Row.query sk ek`, distinguish two
adaptive row-query streams `chooseRow₀` vs `chooseRow₁`. -/
@[expose] noncomputable def RowSelector.oracleQueryGame {d' Q p B m_col q d : ℕ}
    (Row : RowSelector d' Q p B) {PubCtx : Type} (pubDist : PMF PubCtx)
    (getCols : PubCtx → Fin d → Fin m_col → ZMod q)
    (chooseRow : (k : Fin d) → Row.EvalKey → PubCtx → (Fin k.val → Row.Query) → Fin B × Fin d')
    (D_row : Row.EvalKey → PubCtx → (Fin d → Row.Query) → ProbComp Bool) : Game := do
  let (sk, ek) ← ProbComp.eval Row.keyGen
  let ctx ← pubDist
  let rqs ← ProbComp.eval (rowQueryPrefixLoop Row sk ek
    (fun k ek' pref => chooseRow k ek' ctx (fun i => (pref i).2))
    d le_rfl (getCols ctx))
  ProbComp.eval (D_row ek ctx rqs)

/-- Adaptive `Row` oracle distinguishing advantage between two row-index streams. -/
@[expose] noncomputable def RowSelector.oracleQueryAdv {d' Q p B m_col q d : ℕ}
    (Row : RowSelector d' Q p B) {PubCtx : Type} (pubDist : PMF PubCtx)
    (getCols : PubCtx → Fin d → Fin m_col → ZMod q)
    (chooseRow₀ chooseRow₁ :
      (k : Fin d) → Row.EvalKey → PubCtx → (Fin k.val → Row.Query) → Fin B × Fin d')
    (D_row : Row.EvalKey → PubCtx → (Fin d → Row.Query) → ProbComp Bool) : ℝ≥0 :=
  Game.advantage
    (Row.oracleQueryGame pubDist getCols chooseRow₀ D_row)
    (Row.oracleQueryGame pubDist getCols chooseRow₁ D_row)

/-- Circular-security game for `(ksks, ct_s)` with chosen message `s` under `Row.rlweSecret sk`
and simultaneous `Row.query sk ek` oracle access. -/
@[expose] noncomputable def expandCircWithRowGame {m m' Q p B m_col q ℓ : ℕ}
    [NeZero Q] [NeZero q]
    (Row : RowSelector (2 ^ m') Q p B)
    (kskAndCtSamp : Negacyclic (ZMod Q) (2 ^ m') → Negacyclic (ZMod q) (2 ^ m) →
      ProbComp (ACLSExpandKey m m' Q ℓ × RLWECt (2 ^ m') Q))
    (secretLaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (errorLaw : PMF (Fin m_col → Fin (2 ^ m) → ZMod q))
    (Δ : ZMod q)
    (useRealExpand : Bool)
    (strat : EpochPIRAdaptiveStrategy (2 ^ m') Q p q m_col (2 ^ m) B Row m m' ℓ)
    (D : Row.EvalKey → ACLSExpandKey m m' Q ℓ → RLWECt (2 ^ m') Q →
      Matrix (Fin m_col) (Fin (2 ^ m)) (ZMod q) →
      (Fin (2 ^ m) → (Fin m_col → ZMod q) × Row.Query) → ProbComp Bool) : Game := do
  let (sk, ek) ← ProbComp.eval Row.keyGen
  let s ← secretLaw
  let (ksks, ct_s) ← if useRealExpand then
      ProbComp.eval (kskAndCtSamp (Row.rlweSecret sk) s)
    else
      PMF.uniformOfFintype (ACLSExpandKey m m' Q ℓ × RLWECt (2 ^ m') Q)
  let A ← PMF.uniformOfFintype (Matrix (Fin m_col) (Fin (2 ^ m)) (ZMod q))
  let E ← errorLaw
  let B_mat : Fin m_col → Fin (2 ^ m) → ZMod q := fun r k =>
    (A *ᵥ epochSecret (two_pow_ne_zero m) s k) r + E r k
  let tr ← ProbComp.eval (adaptivePrefixLoop Δ
    (fun k (_ : Unit) _ pref => (strat.choose k (ek, ksks, ct_s, A) pref).2)
    (fun k (_ : Unit) _ pref => Row.query sk ek (strat.choose k (ek, ksks, ct_s, A) pref).1)
    A () (2 ^ m) le_rfl (fun j r => B_mat r j))
  ProbComp.eval (D ek ksks ct_s A tr)

/-- Real adaptive `EpochPIR[Col, Row]` experiment view for strategy `strat`. -/
@[expose] noncomputable def epochPIRRealView {m m' Q p B m_col q ℓ : ℕ} [NeZero Q] [NeZero q]
    (Row : RowSelector (2 ^ m') Q p B)
    (kskAndCtSamp : Negacyclic (ZMod Q) (2 ^ m') → Negacyclic (ZMod q) (2 ^ m) →
      ProbComp (ACLSExpandKey m m' Q ℓ × RLWECt (2 ^ m') Q))
    (secretLaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (errorLaw : PMF (Fin m_col → Fin (2 ^ m) → ZMod q))
    (Δ : ZMod q)
    (strat : EpochPIRAdaptiveStrategy (2 ^ m') Q p q m_col (2 ^ m) B Row m m' ℓ)
    (D : Row.EvalKey → ACLSExpandKey m m' Q ℓ → RLWECt (2 ^ m') Q →
      Matrix (Fin m_col) (Fin (2 ^ m)) (ZMod q) →
      (Fin (2 ^ m) → (Fin m_col → ZMod q) × Row.Query) → ProbComp Bool) : Game :=
  expandCircWithRowGame Row kskAndCtSamp secretLaw errorLaw Δ true strat D

private theorem rowQueryPrefixLoop_eq_on_prefix {d' Q p B m_col q d : ℕ}
    (Row : RowSelector d' Q p B) (sk : Row.SecretKey) (ek : Row.EvalKey)
    (cs : Fin d → Fin m_col → ZMod q)
    (choose₀ choose₁ : (k : Fin d) → Row.EvalKey →
      (Fin k.val → (Fin m_col → ZMod q) × Row.Query) → Fin B × Fin d')
    (heq : ∀ (k : Fin d) (rqs : Fin k.val → Row.Query),
      choose₀ k ek (fun i => (cs (Fin.castLT i (lt_trans i.isLt k.isLt)), rqs i)) =
        choose₁ k ek (fun i => (cs (Fin.castLT i (lt_trans i.isLt k.isLt)), rqs i))) :
    ∀ (t : ℕ) (ht : t ≤ d),
      rowQueryPrefixLoop Row sk ek choose₀ t ht (fun i => cs (Fin.castLE ht i)) =
        rowQueryPrefixLoop Row sk ek choose₁ t ht (fun i => cs (Fin.castLE ht i))
  | 0, _ => rfl
  | t + 1, ht => by
      simp only [rowQueryPrefixLoop]
      have hinit : Fin.init (fun i : Fin (t + 1) => cs (Fin.castLE ht i)) =
          fun i : Fin t => cs (Fin.castLE (Nat.le_of_succ_le ht) i) := rfl
      rw [hinit, rowQueryPrefixLoop_eq_on_prefix Row sk ek cs choose₀ choose₁ heq t
        (Nat.le_of_succ_le ht)]
      congr 1; funext rqs
      have hq : choose₀ ⟨t, ht⟩ ek
          (fun i => ((fun i => cs (Fin.castLE (Nat.le_of_succ_le ht) i)) i, rqs i)) =
          choose₁ ⟨t, ht⟩ ek
          (fun i => ((fun i => cs (Fin.castLE (Nat.le_of_succ_le ht) i)) i, rqs i)) :=
        heq ⟨t, ht⟩ rqs
      rw [hq]

/-- **EpochPIR Theorem 3.8(b) (`epochPIR_compose_adaptive_privacy_le`)**:
3-hybrid composition (Def A.2) bounding the adaptive distinguishing advantage of
`EpochPIR[Col, Row]` between ANY two adaptive `d`-query strategies `strat₀, strat₁` by
`rowOracleAdv + 2 * moduleLWEAdv_col + circAdv_expand`, where:
- `rowOracleAdv` is the single adaptive `Row.oracleQueryAdv` hop on uniform `Col` transcripts,
- `moduleLWEAdv_col` is the rank-`1`, `m_col`-sample `ModuleLWE.advantage` (Theorem 3.2),
- `circAdv_expand` is the `aclsExpand` key-decoupling circular-security advantage. -/
theorem epochPIR_compose_adaptive_privacy_le
    {m m' Q p B m_col q ℓ : ℕ} [NeZero Q] [NeZero q]
    (Row : RowSelector (2 ^ m') Q p B)
    (kskAndCtSamp : Negacyclic (ZMod Q) (2 ^ m') → Negacyclic (ZMod q) (2 ^ m) →
      ProbComp (ACLSExpandKey m m' Q ℓ × RLWECt (2 ^ m') Q))
    {secretLaw : PMF (Negacyclic (ZMod q) (2 ^ m))}
    (hrev : NegacyclicRevInvariant secretLaw)
    (errorLaw : PMF (Fin m_col → Fin (2 ^ m) → ZMod q))
    (Δ : ZMod q)
    (strat₀ strat₁ : EpochPIRAdaptiveStrategy (2 ^ m') Q p q m_col (2 ^ m) B Row m m' ℓ)
    (D : Row.EvalKey → ACLSExpandKey m m' Q ℓ → RLWECt (2 ^ m') Q →
      Matrix (Fin m_col) (Fin (2 ^ m)) (ZMod q) →
      (Fin (2 ^ m) → (Fin m_col → ZMod q) × Row.Query) → ProbComp Bool) :
    let PubCtx := ACLSExpandKey m m' Q ℓ × RLWECt (2 ^ m') Q ×
      Matrix (Fin m_col) (Fin (2 ^ m)) (ZMod q) × (Fin (2 ^ m) → Fin m_col → ZMod q)
    let pubDist : PMF PubCtx :=
      PMF.uniformOfFintype (ACLSExpandKey m m' Q ℓ × RLWECt (2 ^ m') Q) >>= fun kc =>
        PMF.uniformOfFintype (Matrix (Fin m_col) (Fin (2 ^ m)) (ZMod q)) >>= fun A =>
          PMF.uniformOfFintype (Fin (2 ^ m) → Fin m_col → ZMod q) >>= fun cs =>
            PMF.pure (kc.1, kc.2, A, cs)
    let getCols : PubCtx → Fin (2 ^ m) → Fin m_col → ZMod q := fun ctx => ctx.2.2.2
    let circAdv_expand :=
      Game.advantage
        (expandCircWithRowGame Row kskAndCtSamp secretLaw errorLaw Δ true strat₀ D)
        (expandCircWithRowGame Row kskAndCtSamp secretLaw errorLaw Δ false strat₀ D) +
      Game.advantage
        (expandCircWithRowGame Row kskAndCtSamp secretLaw errorLaw Δ false strat₁ D)
        (expandCircWithRowGame Row kskAndCtSamp secretLaw errorLaw Δ true strat₁ D)
    ∃ D_lwe : Matrix (Fin m_col) (Fin 1) (Fin (2 ^ m) → ZMod q) →
        (Fin m_col → Fin (2 ^ m) → ZMod q) → ProbComp Bool,
      ∃ D_row : Row.EvalKey → PubCtx → (Fin (2 ^ m) → Row.Query) → ProbComp Bool,
      ∃ chooseRow₀ chooseRow₁ : (k : Fin (2 ^ m)) → Row.EvalKey → PubCtx →
          (Fin k.val → Row.Query) → Fin B × Fin (2 ^ m'),
        Game.advantage
            (epochPIRRealView Row kskAndCtSamp secretLaw errorLaw Δ strat₀ D)
            (epochPIRRealView Row kskAndCtSamp secretLaw errorLaw Δ strat₁ D) ≤
          Row.oracleQueryAdv pubDist getCols chooseRow₀ chooseRow₁ D_row +
            2 * ModuleLWE.advantage (secretLaw.map fun s _ => s.coeffs) errorLaw D_lwe +
            circAdv_expand := by
  dsimp only
  let PubCtx := ACLSExpandKey m m' Q ℓ × RLWECt (2 ^ m') Q ×
    Matrix (Fin m_col) (Fin (2 ^ m)) (ZMod q) × (Fin (2 ^ m) → Fin m_col → ZMod q)
  let pubDist : PMF PubCtx :=
    PMF.uniformOfFintype (ACLSExpandKey m m' Q ℓ × RLWECt (2 ^ m') Q) >>= fun kc =>
      PMF.uniformOfFintype (Matrix (Fin m_col) (Fin (2 ^ m)) (ZMod q)) >>= fun A =>
        PMF.uniformOfFintype (Fin (2 ^ m) → Fin m_col → ZMod q) >>= fun cs =>
          PMF.pure (kc.1, kc.2, A, cs)
  let getCols : PubCtx → Fin (2 ^ m) → Fin m_col → ZMod q := fun ctx => ctx.2.2.2
  let chooseRow (st : EpochPIRAdaptiveStrategy (2 ^ m') Q p q m_col (2 ^ m) B Row m m' ℓ) :
      (k : Fin (2 ^ m)) → Row.EvalKey → PubCtx → (Fin k.val → Row.Query) →
        Fin B × Fin (2 ^ m') := fun k ek ctx prev =>
    (st.choose k (ek, ctx.1, ctx.2.1, ctx.2.2.1)
      (fun i => (ctx.2.2.2 (Fin.castLT i (lt_trans i.isLt k.isLt)), prev i))).1
  let D_row : Row.EvalKey → PubCtx → (Fin (2 ^ m) → Row.Query) → ProbComp Bool :=
    fun ek ctx rqs => D ek ctx.1 ctx.2.1 ctx.2.2.1 (fun i => (ctx.2.2.2 i, rqs i))
  let lweDist (st : EpochPIRAdaptiveStrategy (2 ^ m') Q p q m_col (2 ^ m) B Row m m' ℓ) :
      Matrix (Fin m_col) (Fin 1) (Fin (2 ^ m) → ZMod q) →
        (Fin m_col → Fin (2 ^ m) → ZMod q) → ProbComp Bool := fun A_mlwe B_mat => do
    let A := rankOneMatEquiv m_col (2 ^ m) q A_mlwe
    let (sk, ek) ← Row.keyGen
    let (ksks, ct_s) ← ProbComp.uniform (ACLSExpandKey m m' Q ℓ × RLWECt (2 ^ m') Q)
    let tr ← adaptivePrefixLoop Δ
      (fun k (_ : Unit) _ pref => (st.choose k (ek, ksks, ct_s, A) pref).2)
      (fun k (_ : Unit) _ pref => Row.query sk ek (st.choose k (ek, ksks, ct_s, A) pref).1)
      A () (2 ^ m) le_rfl (fun j r => B_mat r j)
    D ek ksks ct_s A tr
  have hsec_eq : (secretLaw.map fun s : Negacyclic (ZMod q) (2 ^ m) => fun _ : Fin 1 => s.coeffs) =
      secretLaw.map fun s => fun _ : Fin 1 => (negacyclicRev s.coeffs).coeffs := by
    conv_lhs => rw [← hrev]
    rw [PMF.map_comp]; rfl
  have hlwe_real : ∀ st, expandCircWithRowGame Row kskAndCtSamp secretLaw errorLaw Δ false st D =
      ModuleLWE.realGame (secretLaw.map fun s _ => s.coeffs) errorLaw (lweDist st) := fun st => by
    rw [hsec_eq]
    unfold expandCircWithRowGame ModuleLWE.realGame
    simp only [Bool.false_eq_true, ↓reduceIte, ModuleLWE.eval_realExperiment, lweDist,
      ProbComp.eval_bind, ProbComp.eval_uniform, PMF.map, PMF.bind_bind,
      PMF.monad_bind_eq_bind, Function.comp_def, PMF.pure_bind]
    rw [PMF.bind_comm (ProbComp.eval Row.keyGen) secretLaw]
    refine congrArg (PMF.bind _) (funext fun s => ?_)
    let uKC := PMF.uniformOfFintype (ACLSExpandKey m m' Q ℓ × RLWECt (2 ^ m') Q)
    let uA := PMF.uniformOfFintype (Matrix (Fin m_col) (Fin (2 ^ m)) (ZMod q))
    let F (r : Row.SecretKey × Row.EvalKey) (kc : ACLSExpandKey m m' Q ℓ × RLWECt (2 ^ m') Q)
        (A : Matrix (Fin m_col) (Fin (2 ^ m)) (ZMod q))
        (E : Fin m_col → Fin (2 ^ m) → ZMod q) : PMF Bool :=
      (adaptivePrefixLoop Δ
        (fun k (_ : Unit) _ pref => (st.choose k (r.2, kc.1, kc.2, A) pref).2)
        (fun k (_ : Unit) _ pref => Row.query r.1 r.2 (st.choose k (r.2, kc.1, kc.2, A) pref).1)
        A () (2 ^ m) le_rfl
        (fun j r_i => (A *ᵥ epochSecret (two_pow_ne_zero m) s j) r_i + E r_i j)).eval.bind
        fun tr => (D r.2 kc.1 kc.2 A tr).eval
    change (Row.keyGen.eval.bind fun r => uKC.bind fun kc => uA.bind fun A =>
      errorLaw.bind fun E => F r kc A E) = _
    have hs1 : ∀ r kc, (uA.bind fun A => errorLaw.bind fun E => F r kc A E) =
        errorLaw.bind fun E => uA.bind fun A => F r kc A E := fun _ _ => PMF.bind_comm uA errorLaw _
    have hs2 : ∀ r, (uKC.bind fun kc => errorLaw.bind fun E => uA.bind fun A => F r kc A E) =
        errorLaw.bind fun E => uKC.bind fun kc => uA.bind fun A => F r kc A E :=
      fun _ => PMF.bind_comm uKC errorLaw _
    simp_rw [hs1, hs2]
    rw [PMF.bind_comm Row.keyGen.eval errorLaw]
    refine congrArg (PMF.bind _) (funext fun E => ?_)
    have hs3 : ∀ r, (uKC.bind fun kc => uA.bind fun A => F r kc A E) =
        uA.bind fun A => uKC.bind fun kc => F r kc A E := fun _ => PMF.bind_comm uKC uA _
    simp_rw [hs3]
    rw [PMF.bind_comm Row.keyGen.eval uA]
    dsimp only [uA]
    rw [← Cslib.Probability.PMF.uniformOfFintype_map_equiv (rankOneMatEquiv m_col (2 ^ m) q),
      PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun A_mlwe => ?_)
    dsimp only [Function.comp_def, F]
    have hB : ∀ r_i j,
        ((rankOneMatEquiv m_col (2 ^ m) q A_mlwe) *ᵥ epochSecret (two_pow_ne_zero m) s j) r_i +
          E r_i j =
        ModuleLWE.sample A_mlwe (fun _ => (negacyclicRev s.coeffs).coeffs) E r_i j := by
      intro r_i j
      rw [mulVec_epochSecret_eq_negacyclicRev, Negacyclic.coeffs_mul, Negacyclic.coeffs_ofCoeffs]
      simp only [ModuleLWE.sample, moduleSISMap, Pi.add_apply, rankOneMatEquiv]
      rw [Fin.sum_univ_one]
      rfl
    simp_rw [hB]
    rfl
  have hlwe_rand : ∀ st, Row.oracleQueryGame pubDist getCols (chooseRow st) D_row =
      ModuleLWE.randomGame (lweDist st) := fun st => by
    unfold RowSelector.oracleQueryGame ModuleLWE.randomGame
    simp only [ModuleLWE.eval_randomExperiment, lweDist, ProbComp.eval_bind, ProbComp.eval_uniform,
      PMF.monad_bind_eq_bind, pubDist, PMF.bind_bind, PMF.pure_bind]
    have h1 : ∀ A_mlwe : Matrix (Fin m_col) (Fin 1) (Fin (2 ^ m) → ZMod q),
        ((PMF.uniformOfFintype (Fin m_col → Fin (2 ^ m) → ZMod q)).bind fun B_mat =>
          (ProbComp.eval Row.keyGen).bind fun r =>
            (PMF.uniformOfFintype (ACLSExpandKey m m' Q ℓ × RLWECt (2 ^ m') Q)).bind fun kc =>
              ((adaptivePrefixLoop Δ
                  (fun k (_ : Unit) _ pref =>
                    (st.choose k (r.2, kc.1, kc.2, rankOneMatEquiv m_col (2 ^ m) q A_mlwe) pref).2)
                  (fun k (_ : Unit) _ pref => Row.query r.1 r.2
                    (st.choose k (r.2, kc.1, kc.2, rankOneMatEquiv m_col (2 ^ m) q A_mlwe) pref).1)
                  (rankOneMatEquiv m_col (2 ^ m) q A_mlwe) () (2 ^ m) le_rfl
                  (fun j r_i => B_mat r_i j)).eval.bind
                fun tr => (D r.2 kc.1 kc.2 (rankOneMatEquiv m_col (2 ^ m) q A_mlwe) tr).eval)) =
        (ProbComp.eval Row.keyGen).bind fun r =>
          (PMF.uniformOfFintype (ACLSExpandKey m m' Q ℓ × RLWECt (2 ^ m') Q)).bind fun kc =>
            (PMF.uniformOfFintype (Fin (2 ^ m) → Fin m_col → ZMod q)).bind fun cs =>
              ((rowQueryPrefixLoop Row r.1 r.2 (fun k ek' pref =>
                  chooseRow st k ek' (kc.1, kc.2, rankOneMatEquiv m_col (2 ^ m) q A_mlwe, cs)
                    (fun i => (pref i).2)) (2 ^ m) le_rfl cs).eval.bind fun rqs =>
                (D_row r.2 (kc.1, kc.2, rankOneMatEquiv m_col (2 ^ m) q A_mlwe, cs) rqs).eval) :=
      fun A_mlwe => by
        rw [PMF.bind_comm]
        refine congrArg (PMF.bind _) (funext fun r => ?_)
        rw [PMF.bind_comm]
        refine congrArg (PMF.bind _) (funext fun kc => ?_)
        let sw := funSwapEquiv (Fin m_col) (Fin (2 ^ m)) (ZMod q)
        rw [← Cslib.Probability.PMF.uniformOfFintype_map_equiv sw.symm, PMF.bind_map]
        dsimp only [Function.comp_def]
        rw [← PMF.bind_bind]
        have heq_ad :
            (PMF.uniformOfFintype (Fin (2 ^ m) → Fin m_col → ZMod q)).bind (fun B_cols =>
              (adaptivePrefixLoop Δ
                (fun k (_ : Unit) _ pref =>
                  (st.choose k (r.2, kc.1, kc.2, rankOneMatEquiv m_col (2 ^ m) q A_mlwe) pref).2)
                (fun k (_ : Unit) _ pref => Row.query r.1 r.2
                  (st.choose k (r.2, kc.1, kc.2, rankOneMatEquiv m_col (2 ^ m) q A_mlwe) pref).1)
                (rankOneMatEquiv m_col (2 ^ m) q A_mlwe) () (2 ^ m) le_rfl
                (fun j r_i => sw.symm B_cols r_i j)).eval) =
            (idealPrefixLoop
              (fun k (_ : Unit) _ pref => Row.query r.1 r.2
                (st.choose k (r.2, kc.1, kc.2, rankOneMatEquiv m_col (2 ^ m) q A_mlwe) pref).1)
              (rankOneMatEquiv m_col (2 ^ m) q A_mlwe) () (2 ^ m) le_rfl).eval :=
          eval_adaptivePrefixLoop_uniform Δ
            (fun k (_ : Unit) _ pref =>
              (st.choose k (r.2, kc.1, kc.2, rankOneMatEquiv m_col (2 ^ m) q A_mlwe) pref).2)
            (fun k (_ : Unit) _ pref => Row.query r.1 r.2
              (st.choose k (r.2, kc.1, kc.2, rankOneMatEquiv m_col (2 ^ m) q A_mlwe) pref).1)
            (rankOneMatEquiv m_col (2 ^ m) q A_mlwe) () (2 ^ m) le_rfl
        rw [heq_ad]
        have hideal := eval_idealPrefixLoop_eq_rowQueryPrefixLoop Row r.1 r.2 Unit ()
          (rankOneMatEquiv m_col (2 ^ m) q A_mlwe)
          (fun k ek' pref =>
            (st.choose k (ek', kc.1, kc.2, rankOneMatEquiv m_col (2 ^ m) q A_mlwe) pref).1)
          (2 ^ m) le_rfl
        rw [hideal, PMF.bind_bind]
        refine congrArg (PMF.bind _) (funext fun cs => ?_)
        rw [PMF.map, PMF.bind_bind]
        have hrq_eq :
            rowQueryPrefixLoop Row r.1 r.2
              (fun k ek' pref =>
                (st.choose k (ek', kc.1, kc.2, rankOneMatEquiv m_col (2 ^ m) q A_mlwe) pref).1)
              (2 ^ m) le_rfl cs =
            rowQueryPrefixLoop Row r.1 r.2
              (fun k ek' pref =>
                chooseRow st k ek' (kc.1, kc.2, rankOneMatEquiv m_col (2 ^ m) q A_mlwe, cs)
                  (fun i => (pref i).2))
              (2 ^ m) le_rfl cs := by
          refine rowQueryPrefixLoop_eq_on_prefix Row r.1 r.2 cs
            (fun k ek' pref =>
              (st.choose k (ek', kc.1, kc.2, rankOneMatEquiv m_col (2 ^ m) q A_mlwe) pref).1)
            (fun k ek' pref =>
              chooseRow st k ek' (kc.1, kc.2, rankOneMatEquiv m_col (2 ^ m) q A_mlwe, cs)
                (fun i => (pref i).2))
            (fun _ _ => rfl) (2 ^ m) le_rfl
        rw [hrq_eq]
        refine congrArg (PMF.bind _) (funext fun rqs => ?_)
        dsimp only [Function.comp_def]
        rw [PMF.pure_bind]
    simp_rw [h1]
    rw [PMF.bind_comm (PMF.uniformOfFintype (Matrix _ _ _)) Row.keyGen.eval]
    refine congrArg (PMF.bind _) (funext fun (r : Row.SecretKey × Row.EvalKey) => ?_)
    rw [PMF.bind_comm]
    dsimp only [getCols]
    rw [← Cslib.Probability.PMF.uniformOfFintype_map_equiv (rankOneMatEquiv m_col (2 ^ m) q),
      PMF.bind_map]
    rfl
  let H0 := expandCircWithRowGame Row kskAndCtSamp secretLaw errorLaw Δ true strat₀ D
  let H1 := expandCircWithRowGame Row kskAndCtSamp secretLaw errorLaw Δ false strat₀ D
  let H4 := expandCircWithRowGame Row kskAndCtSamp secretLaw errorLaw Δ false strat₁ D
  let H5 := expandCircWithRowGame Row kskAndCtSamp secretLaw errorLaw Δ true strat₁ D
  let secCoeff := secretLaw.map fun s : Negacyclic (ZMod q) (2 ^ m) => fun _ : Fin 1 => s.coeffs
  have h12 : Game.advantage H1 (Row.oracleQueryGame pubDist getCols (chooseRow strat₀) D_row) =
      ModuleLWE.advantage secCoeff errorLaw (lweDist strat₀) := by
    dsimp only [H1, secCoeff]
    rw [hlwe_real strat₀, hlwe_rand strat₀]; rfl
  have h34 : Game.advantage (Row.oracleQueryGame pubDist getCols (chooseRow strat₁) D_row) H4 =
      ModuleLWE.advantage secCoeff errorLaw (lweDist strat₁) := by
    dsimp only [H4, secCoeff]
    rw [Game.advantage_comm, hlwe_real strat₁, hlwe_rand strat₁]; rfl
  have htri_all : Game.advantage H0 H5 ≤
      Row.oracleQueryAdv pubDist getCols (chooseRow strat₀) (chooseRow strat₁) D_row +
        (ModuleLWE.advantage secCoeff errorLaw (lweDist strat₀) +
          ModuleLWE.advantage secCoeff errorLaw (lweDist strat₁)) +
        (Game.advantage H0 H1 + Game.advantage H4 H5) := by
    have t1 := Game.advantage_triangle H0 H1 H5
    have t2 := Game.advantage_triangle H1
      (Row.oracleQueryGame pubDist getCols (chooseRow strat₀) D_row) H5
    have t3 := Game.advantage_triangle
      (Row.oracleQueryGame pubDist getCols (chooseRow strat₀) D_row)
      (Row.oracleQueryGame pubDist getCols (chooseRow strat₁) D_row) H5
    have t4 := Game.advantage_triangle
      (Row.oracleQueryGame pubDist getCols (chooseRow strat₁) D_row) H4 H5
    calc Game.advantage H0 H5
        ≤ Game.advantage H0 H1 + Game.advantage H1 H5 := t1
      _ ≤ Game.advantage H0 H1 + (Game.advantage H1
            (Row.oracleQueryGame pubDist getCols (chooseRow strat₀) D_row) +
            Game.advantage (Row.oracleQueryGame pubDist getCols (chooseRow strat₀) D_row) H5) := by
          gcongr
      _ ≤ Game.advantage H0 H1 + (Game.advantage H1
            (Row.oracleQueryGame pubDist getCols (chooseRow strat₀) D_row) +
            (Row.oracleQueryAdv pubDist getCols (chooseRow strat₀) (chooseRow strat₁) D_row +
              (Game.advantage (Row.oracleQueryGame pubDist getCols (chooseRow strat₁) D_row) H4 +
                Game.advantage H4 H5))) := by
          gcongr
          exact t3.trans (by gcongr; exact le_rfl)
      _ = _ := by rw [h12, h34]; ring
  by_cases hle : ModuleLWE.advantage secCoeff errorLaw (lweDist strat₀) ≤
      ModuleLWE.advantage secCoeff errorLaw (lweDist strat₁)
  · exact ⟨lweDist strat₁, D_row, chooseRow strat₀, chooseRow strat₁,
      htri_all.trans (by dsimp only [secCoeff]; rw [two_mul]; gcongr)⟩
  · have hle' := le_of_not_ge hle
    exact ⟨lweDist strat₀, D_row, chooseRow strat₀, chooseRow strat₁,
      htri_all.trans (by dsimp only [secCoeff]; rw [two_mul]; gcongr)⟩

/-! ## Section 4: End-to-End CMux Instantiation
(`epochPIR_cmux_instantiation_correct_and_private`) -/

/-- **End-to-End `EpochPIR[Col, cmuxRowSelector]` Corollary**: instantiates `RowSelector` with
`cmuxRowSelector` (`cmuxTree` + `monomialFold` + `asymModSwitch`), combining exact correctness
across all `2^m` epoch queries (`epochPIR_compose_correct`) and adaptive 3-hybrid privacy
(`epochPIR_compose_adaptive_privacy_le`). -/
theorem epochPIR_cmux_instantiation_correct_and_private
    {m m' v Q q r p b_dec ℓ qA qB B_z B_rgsw B_ksk B_0 B_s B_De m_col : ℕ}
    (hm : m ≤ m') [NeZero Q] [NeZero q] [NeZero p]
    (hQ_odd : Odd Q) (hQ_dec : Q ≤ 2 ^ (ℓ * b_dec))
    (hr_dvd : 2 ^ r ∣ q) (hp2 : 2 ≤ p) (hp_dvd : p ∣ q / 2 ^ r)
    [NeZero (q / 2 ^ r)] (hQ_rem : Q % (q / 2 ^ r) < p)
    (hqA : 0 < qA) (hqB : 0 < qB)
    (zSamp eSamp : ProbComp (Negacyclic ℤ (2 ^ m')))
    (hz : ∀ z_int ∈ (ProbComp.eval zSamp).support, ∀ i : Fin (2 ^ m'), |z_int.coeffs i| ≤ B_z)
    (he : ∀ e_int ∈ (ProbComp.eval eSamp).support, ∀ i : Fin (2 ^ m'), |e_int.coeffs i| ≤ B_rgsw)
    (s_int : Negacyclic ℤ (2 ^ m)) (hs_bd : ∀ j : Fin (2 ^ m), |s_int.coeffs j| ≤ B_s)
    (s_pad : Negacyclic (ZMod (q / 2 ^ r)) (2 ^ m'))
    (hs_supp : ∀ i : Fin (2 ^ m'), 2 ^ m ≤ i.val → s_pad.coeffs i = 0)
    (hs_match : ∀ j : Fin (2 ^ m),
      ((castPoly (q := Q) (bfvPlainLift s_pad)).coeffs (Fin.castLE (Nat.pow_le_pow_right
        (by decide) hm) j) : ZMod Q) = (s_int.coeffs j : ZMod Q))
    (hη_le : hintRoundingNoiseBound r B_De (∑ t : Fin (2 ^ m), (s_int.coeffs t).natAbs) ≤
      (q / 2 ^ r) / p)
    (hnoise :
      2 * p * (colSelectNoiseBound (q / 2 ^ r) Q
          (hintRoundingNoiseBound r B_De (∑ t : Fin (2 ^ m), (s_int.coeffs t).natAbs))
          (hintProductNoiseBound (2 ^ m) (2 ^ m') (q / 2 ^ r) Q B_s
            (2 ^ m * B_0 + (2 ^ m - 1) * (ℓ * 2 ^ m' * 2 ^ b_dec * B_ksk))) +
        cmuxRowNoiseBound (2 ^ m') v ℓ (2 ^ b_dec) B_rgsw Q qA qB B_z) + Q % p < Q) :
    let Row := cmuxRowSelector m' v Q p b_dec ℓ qA qB zSamp eSamp
    let B_in := colSelectNoiseBound (q / 2 ^ r) Q
      (hintRoundingNoiseBound r B_De (∑ t : Fin (2 ^ m), (s_int.coeffs t).natAbs))
      (hintProductNoiseBound (2 ^ m) (2 ^ m') (q / 2 ^ r) Q B_s
        (2 ^ m * B_0 + (2 ^ m - 1) * (ℓ * 2 ^ m' * 2 ^ b_dec * B_ksk)))
    (Row.CorrectWithNoiseBound B_in ∧
      ∀ (z_int : Negacyclic ℤ (2 ^ m')),
        (z_int, ()) ∈ (ProbComp.eval Row.keyGen).support →
        ∀ (ksks : ACLSExpandKey m m' Q ℓ),
        IsACLSExpandKey hm b_dec (castPoly (q := Q) z_int) ksks B_ksk →
        ∀ (ct_s : RLWECt (2 ^ m') Q) (e_0 : Negacyclic ℤ (2 ^ m')),
        rlwePhase (castPoly (q := Q) z_int) ct_s =
          aclsQueryScale (q / 2 ^ r) Q m • castPoly (q := Q) (bfvPlainLift s_pad) +
            castPoly e_0 →
        (∀ i : Fin (2 ^ m'), |e_0.coeffs i| ≤ B_0) →
        ∀ (D : Fin (2 ^ v) → Fin (2 ^ m') → Fin (2 ^ m) → ZMod p)
          (H : Fin (2 ^ v) → Fin (2 ^ m') → Fin (2 ^ m) → ZMod q)
          (k : Fin (2 ^ m)) (bStar : Fin (2 ^ v)) (lStar : Fin (2 ^ m')) (jStar : Fin (2 ^ m))
          (e_k : Fin (2 ^ m) → ℤ),
        (∀ (b : Fin (2 ^ v)) (i : Fin (2 ^ m')),
          |∑ t : Fin (2 ^ m), ((D b i t).val : ℤ) * e_k t| ≤ B_De) →
        ∀ (q_row : Row.Query),
        q_row ∈ (ProbComp.eval (Row.query z_int () (bStar, lStar))).support →
        Row.decode z_int (bStar, lStar)
          (Row.select () q_row fun b =>
            colSelect (roundAns r q (fun b' i =>
              H b' i ⬝ᵥ epochSecret (two_pow_ne_zero m)
                (castPoly (q := q) s_int) k +
                ∑ t : Fin (2 ^ m), ((D b' i t).val : ZMod q) * (e_k t : ZMod q) +
                ((q / p : ℕ) : ZMod q) * ((D b' i jStar).val : ZMod q)) b)
              (hintProduct (two_pow_ne_zero m) (aclsExpand hm b_dec ksks ct_s)
                (roundHint r q H) b k)) =
          D bStar lStar jStar) ∧
    (∀ (kskAndCtSamp : Negacyclic (ZMod Q) (2 ^ m') →
          Negacyclic (ZMod (q / 2 ^ r)) (2 ^ m) →
          ProbComp (ACLSExpandKey m m' Q ℓ × RLWECt (2 ^ m') Q))
        (secretLaw : PMF (Negacyclic (ZMod (q / 2 ^ r)) (2 ^ m))),
        NegacyclicRevInvariant secretLaw →
        ∀ (errorLaw : PMF (Fin m_col → Fin (2 ^ m) → ZMod (q / 2 ^ r)))
          (Δ : ZMod (q / 2 ^ r))
          (strat₀ strat₁ :
            EpochPIRAdaptiveStrategy (2 ^ m') Q p (q / 2 ^ r) m_col (2 ^ m) (2 ^ v) Row m m' ℓ)
          (AdvD : Row.EvalKey → ACLSExpandKey m m' Q ℓ → RLWECt (2 ^ m') Q →
            Matrix (Fin m_col) (Fin (2 ^ m)) (ZMod (q / 2 ^ r)) →
            (Fin (2 ^ m) → (Fin m_col → ZMod (q / 2 ^ r)) × Row.Query) → ProbComp Bool),
      let PubCtx := ACLSExpandKey m m' Q ℓ × RLWECt (2 ^ m') Q ×
        Matrix (Fin m_col) (Fin (2 ^ m)) (ZMod (q / 2 ^ r)) ×
        (Fin (2 ^ m) → Fin m_col → ZMod (q / 2 ^ r))
      let pubDist : PMF PubCtx :=
        PMF.uniformOfFintype (ACLSExpandKey m m' Q ℓ × RLWECt (2 ^ m') Q) >>= fun kc =>
          PMF.uniformOfFintype (Matrix (Fin m_col) (Fin (2 ^ m)) (ZMod (q / 2 ^ r))) >>= fun A =>
            PMF.uniformOfFintype (Fin (2 ^ m) → Fin m_col → ZMod (q / 2 ^ r)) >>= fun cs =>
              PMF.pure (kc.1, kc.2, A, cs)
      let getCols : PubCtx → Fin (2 ^ m) → Fin m_col → ZMod (q / 2 ^ r) :=
        fun ctx => ctx.2.2.2
      let circAdv_expand :=
        Game.advantage
          (expandCircWithRowGame Row kskAndCtSamp secretLaw errorLaw Δ true strat₀ AdvD)
          (expandCircWithRowGame Row kskAndCtSamp secretLaw errorLaw Δ false strat₀ AdvD) +
        Game.advantage
          (expandCircWithRowGame Row kskAndCtSamp secretLaw errorLaw Δ false strat₁ AdvD)
          (expandCircWithRowGame Row kskAndCtSamp secretLaw errorLaw Δ true strat₁ AdvD)
      ∃ D_lwe : Matrix (Fin m_col) (Fin 1) (Fin (2 ^ m) → ZMod (q / 2 ^ r)) →
          (Fin m_col → Fin (2 ^ m) → ZMod (q / 2 ^ r)) → ProbComp Bool,
        ∃ D_row : Row.EvalKey → PubCtx → (Fin (2 ^ m) → Row.Query) → ProbComp Bool,
          ∃ chooseRow₀ chooseRow₁ : (k : Fin (2 ^ m)) → Row.EvalKey → PubCtx →
              (Fin k.val → Row.Query) → Fin (2 ^ v) × Fin (2 ^ m'),
            Game.advantage
                (epochPIRRealView Row kskAndCtSamp secretLaw errorLaw Δ strat₀ AdvD)
                (epochPIRRealView Row kskAndCtSamp secretLaw errorLaw Δ strat₁ AdvD) ≤
              Row.oracleQueryAdv pubDist getCols chooseRow₀ chooseRow₁ D_row +
                2 * ModuleLWE.advantage (secretLaw.map fun s _ => s.coeffs) errorLaw D_lwe +
                circAdv_expand) := by
  dsimp only
  let Row := cmuxRowSelector m' v Q p b_dec ℓ qA qB zSamp eSamp
  let B_in := colSelectNoiseBound (q / 2 ^ r) Q
    (hintRoundingNoiseBound r B_De (∑ t : Fin (2 ^ m), (s_int.coeffs t).natAbs))
    (hintProductNoiseBound (2 ^ m) (2 ^ m') (q / 2 ^ r) Q B_s
      (2 ^ m * B_0 + (2 ^ m - 1) * (ℓ * 2 ^ m' * 2 ^ b_dec * B_ksk)))
  have hRow : Row.CorrectWithNoiseBound B_in :=
    cmuxRowSelector_correct m' v Q p b_dec ℓ qA qB B_z B_rgsw B_in hp2 hQ_dec hqA hqB
      zSamp eSamp hz he hnoise
  refine ⟨⟨hRow, fun z_int hz_supp ksks hksk ct_s e_0 hct_s he0 D H k bStar lStar jStar
      e_k he_De q_row hq_row =>
    epochPIR_compose_correct hm hQ_odd hQ_dec hr_dvd hp2 hp_dvd hQ_rem Row hRow
      z_int () hz_supp s_int hs_bd s_pad hs_supp hs_match ksks hksk ct_s e_0 hct_s he0
      D H k bStar lStar jStar e_k he_De hη_le le_rfl q_row hq_row⟩,
    fun kskAndCtSamp secretLaw hrev errorLaw Δ strat₀ strat₁ AdvD =>
      epochPIR_compose_adaptive_privacy_le Row kskAndCtSamp hrev errorLaw Δ strat₀ strat₁ AdvD⟩

/-! ## Section 5: Concrete Non-Vacuity Witnesses (`d = 4, d' = 8, B = 2, r = 1, q = 32,
q' = 16, p = 2, Q = 65537`) -/

/-- Concrete EpochPIR witness secret `s_int = ![1, 0, 1, 0] ∈ Negacyclic ℤ 4`
(`B_s = 1`, `‖s_int‖_1 = 2`). -/
@[expose] def epWitnessSInt : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, 0, 1, 0]

/-- Concrete zero-padded secret `s_pad ∈ Negacyclic (ZMod 16) 8`. -/
@[expose] def epWitnessSPad : Negacyclic (ZMod 16) 8 :=
  Negacyclic.ofCoeffs ![1, 0, 1, 0, 0, 0, 0, 0]

/-- Concrete RLWE secret key `z_int ∈ Negacyclic ℤ 8` (`B_z = 1`). -/
@[expose] def epWitnessZInt : Negacyclic ℤ 8 :=
  Negacyclic.ofCoeffs ![1, 0, -1, 0, 0, 1, 0, 0]

/-- Concrete RLWE secret key `z ∈ Negacyclic (ZMod 65537) 8`. -/
@[expose] def epWitnessZ : Negacyclic (ZMod 65537) 8 := castPoly epWitnessZInt

/-- Concrete `2 × 4` SimplePIR matrix `A` over `ZMod 32` for the Lemma 3.1 witness. -/
@[expose] def epWitnessA : Matrix (Fin 2) (Fin 4) (ZMod 32) := ![![3, 5, 7, 11], ![13, 17, 19, 23]]

/-- Concrete `2 × 8 × 4` partitioned database `D` over `ZMod 2` (`B = 2, d' = 8, d = 4`). -/
@[expose] def epWitnessD : Fin 2 → Fin 8 → Fin 4 → ZMod 2 :=
  fun b i t => (((b.val + 1) * (i.val + 1) + t.val) : ZMod 2)

/-- Concrete `2 × 8 × 4` SimplePIR hint table `H` over `ZMod 32` (`q = 32`). -/
@[expose] def epWitnessH : Fin 2 → Fin 8 → Fin 4 → ZMod 32 :=
  fun b i t => (((3 * b.val + 5 * i.val + 7 * t.val + 1) % 32 : ℕ) : ZMod 32)

/-- Concrete nonzero LWE query noise `e_k` for each epoch query `k : Fin 4` (`‖D *ᵥ e_k‖_∞ ≤ 1`). -/
@[expose] def epWitnessEK : Fin 4 → Fin 4 → ℤ := fun k t => if t = k then 1 else 0

/-- Concrete initial `aclsExpand` noise `e_0 ∈ Negacyclic ℤ 8` (`B_0 = 1`). -/
@[expose] def epWitnessE0 : Negacyclic ℤ 8 := Negacyclic.ofCoeffs ![1, 0, -1, 0, 1, 0, -1, 0]

/-- Concrete `aclsExpand` mask `a_s ∈ Negacyclic (ZMod 65537) 8`. -/
@[expose] def epWitnessMask : Negacyclic (ZMod 65537) 8 :=
  Negacyclic.ofCoeffs ![17, 43, 91, 128, 5, 77, 199, 211]

/-- Concrete `aclsExpand` Galois KSK masks for `m = 2, m' = 3, b_dec = 2, ℓ = 9, Q = 65537`. -/
@[expose] def epWitnessKskA : Fin 2 → Fin 9 → Negacyclic (ZMod 65537) 8 :=
  fun r j => Negacyclic.ofCoeffs fun i =>
    (((r.val + 1) * 13 + j.val * 7 + i.val * 5 + 1 : ℕ) : ZMod 65537)

/-- Concrete clean `ACLSExpandKey 2 3 65537 9` for the end-to-end witness. -/
@[expose] def epWitnessKskClean : ACLSExpandKey 2 3 65537 9 := fun r j =>
  let hk : Odd (2 ^ 3 / 2 ^ r.val + 1) :=
    odd_two_pow_div_add_one (Nat.lt_of_lt_of_le r.isLt (by decide))
  (epWitnessKskA r j, epWitnessKskA r j * epWitnessZ +
    (2 ^ (j.val * 2) : ZMod 65537) • galoisAutomorph (two_pow_ne_zero 3) _ hk epWitnessZ)

/-- Concrete nonzero KSK error (`B_ksk = 1`) for the noisy `hintProduct` witness. -/
@[expose] def epWitnessEKsk : Fin 2 → Fin 9 → Negacyclic ℤ 8 :=
  fun r j => Negacyclic.ofCoeffs fun i => if i.val = (r.val + j.val) % 8 then 1 else 0

/-- Concrete packed `ct_s` encrypting `epWitnessSPad` under `epWitnessZ` with noise
`epWitnessE0`. -/
@[expose] def epWitnessCtS : RLWECt 8 65537 :=
  (epWitnessMask,
    epWitnessMask * epWitnessZ +
      aclsQueryScale 16 65537 2 • castPoly (bfvPlainLift epWitnessSPad) +
      castPoly epWitnessE0)

/-- Concrete nonzero RGSW noise (`B_rgsw = 1`) for the CMux `RowSelector`. -/
@[expose] def epWitnessRgswE : Fin 9 → Negacyclic ℤ 8 :=
  fun j => Negacyclic.ofCoeffs fun i => if i.val = j.val % 8 then (-1) ^ j.val else 0

/-- Concrete RGSW mask polynomial vector for `cmuxRowSelector`. -/
@[expose] def epWitnessRgswA (tag : ℕ) : Fin 9 → Negacyclic (ZMod 65537) 8 := fun j =>
  Negacyclic.ofCoeffs fun i => ((tag * 19 + j.val * 11 + i.val * 3 + 2 : ℕ) : ZMod 65537)

/-- Concrete target schedule `(bStar_k, lStar_k, jStar_k)` across all `4` epoch queries
`k = 0, 1, 2, 3`. -/
@[expose] def epWitnessSchedule : Fin 4 → Fin 2 × Fin 8 × Fin 4
  | 0 => (0, 3, 2) | 1 => (1, 5, 0) | 2 => (0, 7, 3) | 3 => (1, 1, 1)

/-- **Concrete Non-Vacuity Witness** (`d = 4, d' = 8, B = 2, r = 1, q = 32, q' = 16, p = 2,
Q = 65537`):
verifies `mul_rotMatrix_row_eq_negacyclicRev`, `hintProduct_eq_bivariateNegacyclicMul` and
§3.5 `w = 2 ∣ 4` windowed slice, `hintRounding_error_le`, `colSelect_phase_and_noise_le`,
and end-to-end `cmuxRowSelector` retrieval across all `4` epoch queries `k = 0, 1, 2, 3` with
nonzero noise and `2 * 2 * 10393 + 1 = 41573 < 65537`. -/
theorem witness_epochPIR_d4_d'8_B2_Q65537 :
    (2 ^ 1 ∣ 32 ∧ 2 ∣ 32 / 2 ^ 1 ∧ Odd 65537 ∧ 65537 ≡ 1 [MOD 16] ∧ 65537 ≤ 2 ^ (9 * 2)) ∧
    (∀ (r : Fin 2) (k : Fin 4),
      (epWitnessA * rotMatrix (castPoly (q := 32) epWitnessSInt).coeffs) r k =
        (Negacyclic.ofCoeffs (epWitnessA r) *
          negacyclicRev (castPoly (q := 32) epWitnessSInt).coeffs).coeffs k) ∧
    (∀ (b : Fin 2) (k : Fin 4),
      (hintBivariatePoly (Q := 65537) (two_pow_ne_zero 2) (roundHint 1 32 epWitnessH) b *
        negacyclicRev fun j => (aclsExpand (by decide : 2 ≤ 3) 2 epWitnessKskClean
          epWitnessCtS j).1).coeffs k =
        (hintProduct (two_pow_ne_zero 2)
          (aclsExpand (by decide : 2 ≤ 3) 2 epWitnessKskClean epWitnessCtS)
          (roundHint 1 32 epWitnessH) b k).1 ∧
      ∑ u : Fin (4 / 2), hintWindowProduct (two_pow_ne_zero 2) 2
        (aclsExpand (by decide : 2 ≤ 3) 2 epWitnessKskClean epWitnessCtS)
        (roundHint 1 32 epWitnessH) b u k =
        hintProduct (two_pow_ne_zero 2)
          (aclsExpand (by decide : 2 ≤ 3) 2 epWitnessKskClean epWitnessCtS)
          (roundHint 1 32 epWitnessH) b k) ∧
    (∀ k : Fin 4,
      let (bStar, lStar, jStar) := epWitnessSchedule k
      let sel : Fin 1 → RGSWCt 8 65537 9 := fun _ =>
        rgswEncrypt 2 epWitnessZ (if bStar.val.testBit 0 then 1 else 0)
          (epWitnessRgswA (2 * k.val + 1)) (epWitnessRgswA (2 * k.val + 2))
          epWitnessRgswE epWitnessRgswE
      let C_mono : RGSWCt 8 65537 9 :=
        rgswEncrypt 2 epWitnessZ (negacyclicMonomial (two_pow_ne_zero 3) (2 * 8 - lStar.val))
          (epWitnessRgswA (2 * k.val + 10)) (epWitnessRgswA (2 * k.val + 11))
          epWitnessRgswE epWitnessRgswE
      let K := aclsExpand (by decide : 2 ≤ 3) 2 epWitnessKskClean epWitnessCtS
      let H' := roundHint 1 32 epWitnessH
      let W := fun b : Fin 2 => hintProduct (two_pow_ne_zero 2) K H' b k
      let ans : Fin 2 → Fin 8 → ZMod 32 := fun b i =>
        epWitnessH b i ⬝ᵥ epochSecret (two_pow_ne_zero 2) (castPoly (q := 32) epWitnessSInt) k +
          ∑ t : Fin 4, ((epWitnessD b i t).val : ZMod 32) * (epWitnessEK k t : ZMod 32) +
          ((32 / 2 : ℕ) : ZMod 32) * ((epWitnessD b i jStar).val : ZMod 32)
      let ans' := roundAns 1 32 ans
      let C := fun b : Fin 2 => colSelect (ans' b) (W b)
      cmuxRowDecode (two_pow_ne_zero 3) epWitnessZ
          (cmuxRowSelect 1 2 9 16384 8192 sel C_mono C) =
        epWitnessD bStar lStar jStar) := by
  have hm : (2 : ℕ) ≤ 3 := by decide
  have hs_bd : ∀ j : Fin 4, |epWitnessSInt.coeffs j| ≤ (1 : ℕ) :=
    fun j => by fin_cases j <;> decide
  have hz_bd : ∀ i : Fin 8, |epWitnessZInt.coeffs i| ≤ (1 : ℕ) :=
    fun i => by fin_cases i <;> decide
  have he0_bd : ∀ i : Fin 8, |epWitnessE0.coeffs i| ≤ (1 : ℕ) := fun i => by fin_cases i <;> decide
  have hrgsw_bd : ∀ (j : Fin 9) (i : Fin 8), |(epWitnessRgswE j).coeffs i| ≤ (1 : ℕ) :=
    fun j i => by fin_cases j <;> fin_cases i <;> decide
  have hs_supp : ∀ i : Fin 8, 2 ^ 2 ≤ i.val → epWitnessSPad.coeffs i = 0 := fun i hi => by
    fin_cases i <;> first | exact absurd hi (by decide) | decide
  have hs_match : ∀ j : Fin 4,
      ((castPoly (q := 65537) (bfvPlainLift epWitnessSPad)).coeffs
          (Fin.castLE (by decide) j) : ZMod 65537) = (epWitnessSInt.coeffs j : ZMod 65537) :=
    fun j => by fin_cases j <;> decide
  have hksk : IsACLSExpandKey hm 2 epWitnessZ epWitnessKskClean 0 := fun r => by
    refine ⟨fun _ => 0, fun j => ?_, fun _ i => by simp⟩
    simp only [epWitnessKskClean, rlwePhase, map_zero, add_zero]; ring
  have hct_s : rlwePhase epWitnessZ epWitnessCtS =
      aclsQueryScale 16 65537 2 • castPoly (bfvPlainLift epWitnessSPad) + castPoly epWitnessE0 := by
    simp only [epWitnessCtS, rlwePhase]; ring
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide⟩,
    fun r k => mul_rotMatrix_row_eq_negacyclicRev epWitnessA _ r k,
    fun b k => ⟨(hintProduct_eq_bivariateNegacyclicMul (two_pow_ne_zero 2)
        (aclsExpand hm 2 epWitnessKskClean epWitnessCtS) (roundHint 1 32 epWitnessH) b k).1,
      sum_hintWindowProduct_eq_hintProduct (two_pow_ne_zero 2) (by decide : 2 ≠ 0)
        (by decide : 2 ∣ 4) _ _ b k⟩,
    fun k => ?_⟩
  dsimp only
  let bStar := (epWitnessSchedule k).1
  let lStar := (epWitnessSchedule k).2.1
  let jStar := (epWitnessSchedule k).2.2
  have he_De : ∀ (b : Fin 2) (i : Fin 8),
      |∑ t : Fin 4, ((epWitnessD b i t).val : ℤ) * epWitnessEK k t| ≤ (1 : ℕ) := fun b i => by
    fin_cases k <;> fin_cases b <;> fin_cases i <;> decide
  have hs_l1 : (∑ t : Fin 4, (epWitnessSInt.coeffs t).natAbs) = 2 := by decide
  have hη_le : hintRoundingNoiseBound 1 1 2 ≤ 16 / 2 := by decide
  have hnoise_num :
      2 * 2 * (colSelectNoiseBound 16 65537 (hintRoundingNoiseBound 1 1 2)
          (hintProductNoiseBound 4 8 16 65537 1 (4 * 1 + 3 * (9 * 8 * 4 * 0))) +
        cmuxRowNoiseBound 8 1 9 (2 ^ 2) 1 65537 16384 8192 1) + 65537 % 2 < 65537 := by decide
  let sel : Fin 1 → RGSWCt 8 65537 9 := fun _ =>
    rgswEncrypt 2 epWitnessZ (if bStar.val.testBit 0 then 1 else 0)
      (epWitnessRgswA (2 * k.val + 1)) (epWitnessRgswA (2 * k.val + 2))
      epWitnessRgswE epWitnessRgswE
  let C_mono : RGSWCt 8 65537 9 :=
    rgswEncrypt 2 epWitnessZ (negacyclicMonomial (two_pow_ne_zero 3) (2 * 8 - lStar.val))
      (epWitnessRgswA (2 * k.val + 10)) (epWitnessRgswA (2 * k.val + 11))
      epWitnessRgswE epWitnessRgswE
  have hs_cast_supp : ∀ i : Fin 8, 2 ^ 2 ≤ i.val →
      (castPoly (q := 65537) (bfvPlainLift epWitnessSPad)).coeffs i = 0 := fun i hi => by
    simp only [coeffs_castPoly, coeffs_bfvPlainLift, hs_supp i hi, ZMod.val_zero,
      Nat.cast_zero, Int.cast_zero]
  have hK_ex : ∀ j : Fin 4, ∃ ϵ_j : Negacyclic ℤ 8,
      rlwePhase epWitnessZ (aclsExpand hm 2 epWitnessKskClean epWitnessCtS j) =
        (bfvDelta 65537 16 : ZMod 65537) •
          algebraMap (ZMod 65537) (Negacyclic (ZMod 65537) 8)
            (epWitnessSInt.coeffs j : ZMod 65537) + castPoly ϵ_j ∧
      ∀ i : Fin 8, |ϵ_j.coeffs i| ≤ 4 := fun j => by
    obtain ⟨ϵ_j, hph, hbd⟩ := aclsExpand_phase_and_noise_le (m := 2) (m' := 3) (q := 16)
      (Q := 65537) (ℓ := 9) (B_u := 4) (B_ksk := 0) (B_0 := 1) hm (by decide) 2 (by decide)
      le_rfl epWitnessZ epWitnessKskClean hksk epWitnessCtS
      (castPoly (q := 65537) (bfvPlainLift epWitnessSPad)) epWitnessE0 hs_cast_supp hct_s
      he0_bd j
    refine ⟨ϵ_j, ?_, fun i => (hbd i).trans (by decide)⟩
    simpa [hs_match j] using hph
  choose ϵ hK_ph hK_bd using hK_ex
  have hW_ex : ∀ b : Fin 2, ∃ ϵ_W : Negacyclic ℤ 8,
      rlwePhase epWitnessZ (hintProduct (two_pow_ne_zero 2)
        (aclsExpand hm 2 epWitnessKskClean epWitnessCtS) (roundHint 1 32 epWitnessH) b k) =
        (bfvDelta 65537 16 : ZMod 65537) • castPoly (q := 65537) (bfvPlainLift
          (Negacyclic.ofCoeffs fun i => roundHint 1 32 epWitnessH b i ⬝ᵥ
            epochSecret (two_pow_ne_zero 2) (castPoly (q := 16) epWitnessSInt) k)) +
          castPoly ϵ_W ∧
      ∀ i : Fin 8, |ϵ_W.coeffs i| ≤ hintProductNoiseBound 4 8 16 65537 1 4 := fun b =>
    hintProduct_phase_and_noise_le (two_pow_ne_zero 2) (two_pow_ne_zero 3) epWitnessZ
      epWitnessSInt hs_bd (aclsExpand hm 2 epWitnessKskClean epWitnessCtS) ϵ hK_ph hK_bd
      (roundHint 1 32 epWitnessH) b k
  choose ϵ_W hW_ph hW_bd using hW_ex
  obtain ⟨η, hη_mod, _, hη_bd⟩ := hintRounding_error_le (two_pow_ne_zero 2)
    (by decide : 2 ^ 1 ∣ 32) (by decide : 2 ∣ 32 / 2 ^ 1) epWitnessSInt epWitnessD epWitnessH
    (epWitnessEK k) he_De jStar k
  have hC_ex : ∀ b : Fin 2, ∃ e_Col : Negacyclic ℤ 8,
      rlwePhase epWitnessZ (colSelect (roundAns 1 32 (fun b' i =>
        epWitnessH b' i ⬝ᵥ epochSecret (two_pow_ne_zero 2)
          (castPoly (q := 32) epWitnessSInt) k +
          ∑ t : Fin 4, ((epWitnessD b' i t).val : ZMod 32) * (epWitnessEK k t : ZMod 32) +
          ((32 / 2 : ℕ) : ZMod 32) * ((epWitnessD b' i jStar).val : ZMod 32)) b)
        (hintProduct (two_pow_ne_zero 2) (aclsExpand hm 2 epWitnessKskClean epWitnessCtS)
          (roundHint 1 32 epWitnessH) b k)) =
        (bfvDelta 65537 2 : ZMod 65537) • castPoly (q := 65537) (bfvPlainLift (Negacyclic.ofCoeffs
          fun i => epWitnessD b i jStar)) + castPoly e_Col ∧
      ∀ i : Fin 8, |e_Col.coeffs i| ≤
        colSelectNoiseBound 16 65537 (hintRoundingNoiseBound 1 1 2)
          (hintProductNoiseBound 4 8 16 65537 1 4) := fun b => by
    obtain ⟨e_Col, hph, hbd⟩ := colSelect_phase_and_noise_le (q' := 16) (by decide : 2 ≤ 2)
      (by decide : 2 ∣ 16) (by decide : 65537 % 16 < 2) epWitnessZ
      (hintProduct (two_pow_ne_zero 2) (aclsExpand hm 2 epWitnessKskClean epWitnessCtS)
        (roundHint 1 32 epWitnessH) b k)
      (fun i => roundHint 1 32 epWitnessH b i ⬝ᵥ
        epochSecret (two_pow_ne_zero 2) (castPoly (q := 16) epWitnessSInt) k)
      (ϵ_W b) (hW_ph b) (hW_bd b) _ (fun i => epWitnessD b i jStar) (η b)
      (fun i => hη_mod b i) (fun i => by simpa [hs_l1] using hη_bd b i) hη_le
    exact ⟨e_Col, hph, hbd⟩
  choose e_Col hC_ph hC_bd using hC_ex
  have hdet := cmuxRowSelector_deterministic_correct (d' := 8) (Q := 65537) (p := 2) (v := 1)
    (bDec := 2) (ℓ := 9) (qA := 16384) (qB := 8192) (B_u := 2 ^ 2) (B_rgsw := 1) (B_z := 1)
    (B_in := colSelectNoiseBound 16 65537 (hintRoundingNoiseBound 1 1 2)
      (hintProductNoiseBound 4 8 16 65537 1 4))
    (two_pow_ne_zero 3) (by decide) (by decide) le_rfl (by decide) (by decide)
    epWitnessZInt hz_bd bStar lStar sel (fun _ => epWitnessRgswE) (fun _ => epWitnessRgswE)
    (fun lvl => by
      fin_cases lvl
      exact isRGSWCt_rgswEncrypt _ _ _ _ _ _ _)
    (fun _ => hrgsw_bd) (fun _ => hrgsw_bd)
    C_mono epWitnessRgswE epWitnessRgswE (isRGSWCt_rgswEncrypt _ _ _ _ _ _ _)
    hrgsw_bd hrgsw_bd (fun b => Negacyclic.ofCoeffs fun i => epWitnessD b i jStar) _ e_Col
    hC_ph hC_bd (by simpa using hnoise_num)
  simpa [sel, C_mono, bStar, lStar, jStar, epWitnessZ] using hdet

end PaperLib.InformationTheory.Cryptography.ComputationalPIR
