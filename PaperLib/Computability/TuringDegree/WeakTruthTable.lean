module

public import PaperLib.Computability.TuringDegree.SingleOracle.Use.Basic
public import PaperLib.Computability.TuringDegree.TruthTableDegree

import PaperLib.Computability.TuringDegree.SingleOracle.Substitution
import PaperLib.Computability.TuringDegree.SingleOracle.Use.Compactness
import TauCeti.Computability.RecursiveIn
import TauCeti.Data.PFun.Basic

/-!
# Bounded-Use Partial Functionals, Weak Truth-Table Reducibility, and Weak Truth-Table Degrees

This module develops bounded-use partial functionals on Cantor space `ℕ → Bool`
(`PaperLib.Computability.wttPartialFunctional`), their clopen halting fibers, closed ($\Pi^0_1$)
domains, continuity, and effective closure operations (monotone bound extension, total-functional
inclusion, composition, parity join, single-bit case distinction, and uniform iteration), together
with weak truth-table reducibility (`PaperLib.Computability.WeakTruthTableReducible`), weak
truth-table degrees (`PaperLib.Computability.WeakTruthTableDegree`), and canonical comparison
homomorphisms (`PaperLib.Computability.TruthTableDegree.toWeakTruthTableDegree`,
`PaperLib.Computability.WeakTruthTableDegree.toTuringDegree`), all proved under standard Lean
axioms inside `namespace PaperLib.Computability`.

## Main declarations

- `PaperLib.Computability.exists_monotone_ge_of_computable`,
  `PaperLib.Computability.IsWTTOutputAt`, `PaperLib.Computability.IsWTTHaltAt`,
  `PaperLib.Computability.isClopen_isWTTHaltAt`, `PaperLib.Computability.wttPartialFunctional`,
  `PaperLib.Computability.isClosed_dom_wttPartialFunctional`,
  `PaperLib.Computability.continuous_asSubtype_wttPartialFunctional`,
  `PaperLib.Computability.IsTTFunctional.exists_wttPartialFunctional`,
  `PaperLib.Computability.exists_wttPartialFunctional_comp`,
  `PaperLib.Computability.exists_wttPartialFunctional_cantorJoin`,
  `PaperLib.Computability.exists_wttPartialFunctional_cases`,
  `PaperLib.Computability.exists_wttPartialFunctional_iterate`.
- `PaperLib.Computability.WeakTruthTableReducible`,
  `PaperLib.Computability.WeakTruthTableEquivalent`,
  `PaperLib.Computability.WeakTruthTableDegree`,
  `PaperLib.Computability.WeakTruthTableDegree.ofSet`,
  `PaperLib.Computability.WeakTruthTableDegree.ofCantor`,
  `PaperLib.Computability.TruthTableDegree.toWeakTruthTableDegree`,
  `PaperLib.Computability.WeakTruthTableDegree.toTuringDegree`.

## References

* R. M. Friedberg and H. Rogers, *Reducibility and Completeness for Sets of Integers*,
  Z. Math. Logik Grundlag. Math. 5 (1959), 117–125, doi:10.1002/malq.19590050703.
* R. E. Ladner and L. P. Sasso, *The weak truth table degrees of recursively enumerable sets*,
  Ann. Math. Logic 8(4) (1975), 429–448, doi:10.1016/0003-4843(75)90007-8.
* R. I. Soare, *Recursively Enumerable Sets and Degrees*, Perspectives in Mathematical Logic,
  Springer-Verlag, Berlin, 1987, doi:10.1007/978-3-662-02460-7, ISBN 3-540-15299-7, MR882921.
* P. Odifreddi, *Classical Recursion Theory: The Theory of Functions and Sets of Natural Numbers*,
  North-Holland, Amsterdam, 1989, ISBN 9780444872951.
* P. Odifreddi, *Classical Recursion Theory*, Studies in Logic and the Foundations of
  Mathematics, vol. 143, North-Holland, Amsterdam, 1999,
  doi:10.1016/s0049-237x(99)x8037-2.
-/

public section

namespace PaperLib.Computability

open scoped _root_.Computability
open Encodable Denumerable TauCeti.Oracle.Single PaperLib.Oracle.Single

/-! ### Monotone computable majorants and bounded-use partial functionals -/

/-- Every computable `u : ℕ → ℕ` is bounded above by a monotone computable `u' : ℕ → ℕ`. -/
theorem exists_monotone_ge_of_computable {u : ℕ → ℕ} (hu : Computable u) :
    ∃ u' : ℕ → ℕ, Computable u' ∧ Monotone u' ∧ ∀ n, u n ≤ u' n := by
  let u' : ℕ → ℕ := fun n ↦ Nat.rec (u 0) (fun k acc ↦ max acc (u (k + 1))) n
  have hu' : Computable u' := (Computable.nat_rec Computable.id (Computable.const (u 0))
    (Primrec.nat_max.to_comp.comp (Computable.snd.comp Computable.snd)
      (hu.comp (Computable.succ.comp (Computable.fst.comp Computable.snd)))).to₂).of_eq
    fun _ ↦ rfl
  refine ⟨u', hu', monotone_nat_of_le_succ fun _ ↦ le_max_left _ _, fun n ↦ ?_⟩
  cases n with | zero => exact le_rfl | succ _ => exact le_max_right _ _

section WTTFunctionalHelpers

private lemma oracle_cantorToSet_eq (Y : ℕ → Bool) :
    (cantorToSet Y).oracle = ((fun z ↦ cond (Y z) 1 0 : ℕ → ℕ) : ℕ →. ℕ) := by
  funext z; rw [Set.oracle_apply]; cases h : Y z <;> simp [h]

private lemma setAnswers_cantorToSet_eq (Y : ℕ → Bool) :
    Code.setAnswers (cantorToSet Y) = fun z ↦ some (cond (Y z) 1 0) := by
  funext z; rw [Code.setAnswers_apply]; cases h : Y z <;> simp [h]

private lemma continuous_cantorToBaire :
    Continuous (fun (Y : ℕ → Bool) (z : ℕ) ↦ cond (Y z) (1 : ℕ) 0) :=
  continuous_pi fun z ↦
    (show Continuous (fun b : Bool ↦ cond b (1 : ℕ) 0) from continuous_bot).comp
      (continuous_apply z)

private lemma evaln_use_le_of_forall_ge_none {σ : ℕ → Option ℕ} {B : ℕ}
    (hnone : ∀ z ≥ B, σ z = none) :
    ∀ {k : ℕ} {c : Code} {n : ℕ} {d : Code.Halt}, Code.evaln σ k c n = some d → d.use ≤ B
  | 0, _, _, _, h => by simp at h
  | k + 1, c, n, d, h => by
    induction c generalizing n d with
    | zero | succ | left | right =>
      simp only [Code.evaln_succ_zero_eq_some, Code.evaln_succ_succ_eq_some,
        Code.evaln_succ_left_eq_some, Code.evaln_succ_right_eq_some] at h
      rcases h with ⟨-, rfl⟩; exact Nat.zero_le B
    | oracle =>
      obtain ⟨-, y, hy, rfl⟩ := Code.evaln_succ_oracle_eq_some.1 h
      dsimp only; by_contra hlt; rw [hnone n (by omega)] at hy; cases hy
    | pair _ _ ihf ihg =>
      obtain ⟨-, _, _, hdf, hdg, rfl⟩ := Code.evaln_succ_pair_eq_some.1 h
      exact max_le (ihf _ _ hdf) (ihg _ _ hdg)
    | comp _ _ ihf ihg =>
      obtain ⟨-, _, _, hdg, hdf, rfl⟩ := Code.evaln_succ_comp_eq_some.1 h
      exact max_le (ihg _ _ hdg) (ihf _ _ hdf)
    | prec _ _ ihf ihg =>
      rw [← Nat.pair_unpair n] at h; generalize n.unpair.1 = a, n.unpair.2 = m at h
      cases m with
      | zero => exact ihf _ _ (Code.evaln_succ_prec_zero_eq_some.1 h).2
      | succ _ =>
        obtain ⟨-, _, _, hdi, hd', rfl⟩ := Code.evaln_succ_prec_succ_eq_some.1 h
        exact max_le (evaln_use_le_of_forall_ge_none hnone hdi) (ihg _ _ hd')
    | rfind' _ ihf =>
      rw [← Nat.pair_unpair n] at h
      obtain ⟨-, dx, hdx, ⟨-, rfl⟩ | ⟨-, _, hd', rfl⟩⟩ := Code.evaln_succ_rfind'_eq_some.1 h
      · exact ihf _ dx hdx
      · exact max_le (ihf _ dx hdx) (evaln_use_le_of_forall_ge_none hnone hd')

end WTTFunctionalHelpers

/-- Single-input bounded-use output predicate $H_{c, u, n, b}$: `c` on `n` relative to
`(cantorToSet Y).oracle` halts with output `cond b 1 0` and use at most `u n`. -/
def IsWTTOutputAt (c : Code) (u : ℕ → ℕ) (Y : ℕ → Bool) (n : ℕ) (b : Bool) : Prop :=
  ∃ d ∈ Code.evalHalt (cantorToSet Y).oracle c n, d.output = cond b 1 0 ∧ d.use ≤ u n

theorem isWTTOutputAt_def (c : Code) (u : ℕ → ℕ) (Y : ℕ → Bool) (n : ℕ) (b : Bool) :
    IsWTTOutputAt c u Y n b =
      ∃ d ∈ Code.evalHalt (cantorToSet Y).oracle c n, d.output = cond b 1 0 ∧ d.use ≤ u n := by
  rfl

@[grind =] theorem isWTTOutputAt_iff {c : Code} {u : ℕ → ℕ} {Y : ℕ → Bool} {n : ℕ} {b : Bool} :
    IsWTTOutputAt c u Y n b ↔
      ∃ d ∈ Code.evalHalt (cantorToSet Y).oracle c n, d.output = cond b 1 0 ∧ d.use ≤ u n := by
  exact Iff.rfl

/-- Single-input bounded-use halting predicate $H_{c, u, n}$: `c` on `n` relative to
`(cantorToSet Y).oracle` halts with a `{0, 1}` output and use at most `u n`. -/
def IsWTTHaltAt (c : Code) (u : ℕ → ℕ) (Y : ℕ → Bool) (n : ℕ) : Prop :=
  ∃ d ∈ Code.evalHalt (cantorToSet Y).oracle c n, (d.output = 0 ∨ d.output = 1) ∧ d.use ≤ u n

theorem isWTTHaltAt_def (c : Code) (u : ℕ → ℕ) (Y : ℕ → Bool) (n : ℕ) :
    IsWTTHaltAt c u Y n =
      ∃ d ∈ Code.evalHalt (cantorToSet Y).oracle c n,
        (d.output = 0 ∨ d.output = 1) ∧ d.use ≤ u n := by
  rfl

@[grind =] theorem isWTTHaltAt_iff {c : Code} {u : ℕ → ℕ} {Y : ℕ → Bool} {n : ℕ} :
    IsWTTHaltAt c u Y n ↔
      ∃ d ∈ Code.evalHalt (cantorToSet Y).oracle c n,
        (d.output = 0 ∨ d.output = 1) ∧ d.use ≤ u n := by
  exact Iff.rfl

/-- `IsWTTHaltAt` holds if and only if `IsWTTOutputAt` holds for some Boolean value `b`. -/
theorem isWTTHaltAt_iff_exists_isWTTOutputAt {c : Code} {u : ℕ → ℕ} {Y : ℕ → Bool} {n : ℕ} :
    IsWTTHaltAt c u Y n ↔ ∃ b : Bool, IsWTTOutputAt c u Y n b := by
  refine ⟨fun ⟨d, hd, h01, huse⟩ ↦ ?_, fun ⟨b, d, hd, hout, huse⟩ ↦ ⟨d, hd, ?_, huse⟩⟩
  · rcases h01 with h0 | h1
    · exact ⟨false, d, hd, h0, huse⟩
    · exact ⟨true, d, hd, h1, huse⟩
  · cases b <;> simp [hout]

/-- Truncated-table characterization of `IsWTTOutputAt` via the length-`u n` prefix of `Y`. -/
theorem isWTTOutputAt_iff_exists_evaln_prefix {c : Code} {u : ℕ → ℕ} {Y : ℕ → Bool} {n : ℕ}
    {b : Bool} : IsWTTOutputAt c u Y n b ↔
      ∃ k d, Code.evaln (fun z ↦ (((List.range (u n)).map fun i ↦ cond (Y i) 1 0))[z]?) k c n =
        some d ∧ d.output = cond b 1 0 := by
  refine ⟨fun ⟨d, hd, hout, huse⟩ ↦ ?_, fun ⟨k, d, hk, hout⟩ ↦ ?_⟩
  · obtain ⟨k, hk⟩ := Code.mem_evalHalt_oracle_iff.1 hd
    refine ⟨k, d, Code.evaln_eq_some_of_eqOn hk fun z hz ↦ ?_, hout⟩
    have hzu : z < u n := (Set.mem_Iio.1 hz).trans_le huse
    rw [setAnswers_cantorToSet_eq Y, List.getElem?_map, List.getElem?_range hzu, Option.map_some]
  · have huse : d.use ≤ u n := evaln_use_le_of_forall_ge_none
      (fun z hz ↦ List.getElem?_eq_none (by simp [hz])) hk
    refine ⟨d, Code.mem_evalHalt_oracle_iff.2
      ⟨k, Code.evaln_eq_some_of_forall_lt_use hk fun z hz y hy ↦ ?_⟩, hout, huse⟩
    have hzu : z < u n := hz.trans_le huse
    simp only [List.getElem?_map, List.getElem?_range hzu, Option.map_some,
      Option.some.injEq] at hy
    rw [setAnswers_cantorToSet_eq Y]; dsimp only; rw [hy]

/-- The `false` and `true` bounded-use output fibers at `(c, u, n)` are disjoint. -/
theorem disjoint_isWTTOutputAt (c : Code) (u : ℕ → ℕ) (n : ℕ) :
    Disjoint {Y : ℕ → Bool | IsWTTOutputAt c u Y n false}
      {Y : ℕ → Bool | IsWTTOutputAt c u Y n true} := by
  refine Set.disjoint_left.2 fun Y ⟨d₀, hd₀, hout₀, _⟩ ⟨d₁, hd₁, hout₁, _⟩ ↦ ?_
  rw [Part.mem_unique hd₀ hd₁, hout₁] at hout₀; cases hout₀

/-- `{Y : ℕ → Bool | IsWTTOutputAt c u Y n b}` is clopen in Cantor space `ℕ → Bool`. -/
theorem isClopen_isWTTOutputAt (c : Code) (u : ℕ → ℕ) (n : ℕ) (b : Bool) :
    IsClopen {Y : ℕ → Bool | IsWTTOutputAt c u Y n b} := by
  have heq : {Y : ℕ → Bool | IsWTTOutputAt c u Y n b} = ⋃ v ∈ Finset.range (u n + 1),
      (fun (Y : ℕ → Bool) (z : ℕ) ↦ cond (Y z) (1 : ℕ) 0) ⁻¹'
        {O : ℕ → ℕ | (⟨cond b 1 0, v⟩ : Code.Halt) ∈ Code.evalHalt (O : ℕ →. ℕ) c n} := by
    ext Y; simp only [Set.mem_ofPred_eq, isWTTOutputAt_iff, Set.mem_iUnion, Finset.mem_range,
      Nat.lt_succ_iff, Set.mem_preimage, ← oracle_cantorToSet_eq Y]
    exact ⟨fun ⟨d, hd, hout, huse⟩ ↦ ⟨d.use, huse, hout ▸ hd⟩,
      fun ⟨v, hv, hd⟩ ↦ ⟨⟨cond b 1 0, v⟩, hd, rfl, hv⟩⟩
  rw [heq]; exact isClopen_biUnion_finset fun v _ ↦
    (Code.isClopen_mem_evalHalt c n ⟨cond b 1 0, v⟩).preimage continuous_cantorToBaire

/-- `{Y : ℕ → Bool | IsWTTHaltAt c u Y n}` is clopen in Cantor space `ℕ → Bool`. -/
theorem isClopen_isWTTHaltAt (c : Code) (u : ℕ → ℕ) (n : ℕ) :
    IsClopen {Y : ℕ → Bool | IsWTTHaltAt c u Y n} := by
  have heq : {Y : ℕ → Bool | IsWTTHaltAt c u Y n} =
      {Y | IsWTTOutputAt c u Y n false} ∪ {Y | IsWTTOutputAt c u Y n true} := by
    ext Y; simp [isWTTHaltAt_iff_exists_isWTTOutputAt, Bool.exists_bool]
  rw [heq]; exact (isClopen_isWTTOutputAt c u n false).union (isClopen_isWTTOutputAt c u n true)

/-- The **bounded-use partial functional** $\Phi_{c, u} : (ℕ → \mathrm{Bool}) \to.
(ℕ → \mathrm{Bool})$ induced by a single-oracle program `c` and use bound `u : ℕ → ℕ`. -/
noncomputable def wttPartialFunctional (c : Code) (u : ℕ → ℕ) : (ℕ → Bool) →. (ℕ → Bool) :=
  fun Y ↦ ⟨∀ n : ℕ, IsWTTHaltAt c u Y n, fun hY n ↦
    decide (((Code.evalHalt (cantorToSet Y).oracle c n).get
      (let ⟨d, hd, _, _⟩ := isWTTHaltAt_iff.1 (hY n)
       Part.dom_iff_mem.2 ⟨d, hd⟩)).output = 1)⟩

theorem wttPartialFunctional_def (c : Code) (u : ℕ → ℕ) :
    wttPartialFunctional c u = fun Y ↦ ⟨∀ n : ℕ, IsWTTHaltAt c u Y n, fun hY n ↦
      decide (((Code.evalHalt (cantorToSet Y).oracle c n).get
        (let ⟨d, hd, _, _⟩ := isWTTHaltAt_iff.1 (hY n)
         Part.dom_iff_mem.2 ⟨d, hd⟩)).output = 1)⟩ := by
  rfl

@[simp, grind =] theorem dom_wttPartialFunctional (c : Code) (u : ℕ → ℕ) :
    (wttPartialFunctional c u).Dom = {Y : ℕ → Bool | ∀ n : ℕ, IsWTTHaltAt c u Y n} := by
  rfl

theorem mem_dom_wttPartialFunctional {c : Code} {u : ℕ → ℕ} {Y : ℕ → Bool} :
    Y ∈ (wttPartialFunctional c u).Dom ↔ ∀ n : ℕ, IsWTTHaltAt c u Y n := by
  exact Iff.rfl

/-- Graph membership characterization of `wttPartialFunctional`. -/
@[grind =] theorem mem_wttPartialFunctional_iff {c : Code} {u : ℕ → ℕ} {Y A : ℕ → Bool} :
    A ∈ wttPartialFunctional c u Y ↔ ∀ n : ℕ, ∃ d ∈ Code.evalHalt (cantorToSet Y).oracle c n,
      d.output = cond (A n) 1 0 ∧ d.use ≤ u n := by
  rw [wttPartialFunctional_def, Part.mem_mk_iff]; refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨hY, rfl⟩ n; obtain ⟨d, hd, h01, huse⟩ := hY n
    refine ⟨d, hd, ?_, huse⟩; dsimp only; rw [Part.get_eq_of_mem hd]
    rcases h01 with h0 | h1
    · simp [h0]
    · simp [h1]
  · have hY : ∀ n : ℕ, IsWTTHaltAt c u Y n := fun n ↦ by
      obtain ⟨d, hd, hout, huse⟩ := h n; refine ⟨d, hd, ?_, huse⟩; cases A n <;> simp [hout]
    refine ⟨hY, funext fun n ↦ ?_⟩; obtain ⟨d, hd, hout, _⟩ := h n
    rw [Part.get_eq_of_mem hd, hout]; cases A n <;> rfl

/-- Evaluating `(wttPartialFunctional c u).fn Y hY` yields the unique sequence in
`wttPartialFunctional c u Y`. -/
theorem fn_wttPartialFunctional_mem {c : Code} {u : ℕ → ℕ} {Y : ℕ → Bool}
    (hY : Y ∈ (wttPartialFunctional c u).Dom) :
    (wttPartialFunctional c u).fn Y hY ∈ wttPartialFunctional c u Y := Part.get_mem hY

/-- On `Y ∈ (wttPartialFunctional c u).Dom`, program `c` computes
`cond ((wttPartialFunctional c u).fn Y hY n) 1 0` at every input `n`. -/
theorem cond_fn_wttPartialFunctional_mem_eval {c : Code} {u : ℕ → ℕ} {Y : ℕ → Bool}
    (hY : Y ∈ (wttPartialFunctional c u).Dom) (n : ℕ) :
    cond ((wttPartialFunctional c u).fn Y hY n) 1 0 ∈
      Code.eval (cantorToSet Y).oracle c n :=
  let ⟨_, hd, hout, _⟩ := (mem_wttPartialFunctional_iff.1 (fn_wttPartialFunctional_mem hY)) n
  hout ▸ Code.output_mem_eval hd

/-- The domain `(wttPartialFunctional c u).Dom` is closed in Cantor space `ℕ → Bool`. -/
theorem isClosed_dom_wttPartialFunctional (c : Code) (u : ℕ → ℕ) :
    IsClosed (wttPartialFunctional c u).Dom := by
  have heq : (wttPartialFunctional c u).Dom =
      ⋂ n : ℕ, {Y : ℕ → Bool | IsWTTHaltAt c u Y n} := by
    ext Y; simp
  rw [heq]; exact isClosed_iInter fun n ↦ (isClopen_isWTTHaltAt c u n).1

/-- The domain `(wttPartialFunctional c u).Dom` is compact in Cantor space `ℕ → Bool`. -/
theorem isCompact_dom_wttPartialFunctional (c : Code) (u : ℕ → ℕ) :
    IsCompact (wttPartialFunctional c u).Dom := (isClosed_dom_wttPartialFunctional c u).isCompact

/-- `(wttPartialFunctional c u).asSubtype` is continuous on `(wttPartialFunctional c u).Dom`. -/
@[continuity, fun_prop] theorem continuous_asSubtype_wttPartialFunctional (c : Code) (u : ℕ → ℕ) :
    Continuous (wttPartialFunctional c u).asSubtype := by
  refine continuous_pi fun n ↦ continuous_discrete_rng.2 fun b ↦ ?_
  have heq : (fun Y : (wttPartialFunctional c u).Dom ↦
      (wttPartialFunctional c u).asSubtype Y n) ⁻¹' {b} =
      Subtype.val ⁻¹' {Y : ℕ → Bool | IsWTTOutputAt c u Y n b} := by
    ext ⟨Y, hY⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, isWTTOutputAt_iff]
    obtain ⟨d, hd, hout, huse⟩ := (mem_wttPartialFunctional_iff.1
      (fn_wttPartialFunctional_mem hY)) n
    refine ⟨fun hb ↦ ⟨d, hd, hb ▸ hout, huse⟩, fun ⟨d', hd', hout', _⟩ ↦ ?_⟩
    have heq' : cond ((wttPartialFunctional c u).asSubtype ⟨Y, hY⟩ n) 1 0 = cond b 1 0 :=
      hout.symm.trans (congrArg Code.Halt.output (Part.mem_unique hd hd') |>.trans hout')
    cases h₁ : (wttPartialFunctional c u).asSubtype ⟨Y, hY⟩ n <;> cases b <;> simp_all
  rw [heq]; exact (isClopen_isWTTOutputAt c u n b).2.preimage continuous_subtype_val

/-- Relaxing `u` to `u'` (`∀ n, u n ≤ u' n`) preserves every value of `wttPartialFunctional c u`. -/
theorem wttPartialFunctional_mono_use {c : Code} {u u' : ℕ → ℕ} (hu : ∀ n, u n ≤ u' n)
    {Y A : ℕ → Bool} (h : A ∈ wttPartialFunctional c u Y) :
    A ∈ wttPartialFunctional c u' Y := by
  rw [mem_wttPartialFunctional_iff] at h ⊢
  exact fun n ↦ let ⟨d, hd, hout, huse⟩ := h n; ⟨d, hd, hout, huse.trans (hu n)⟩

/-! ### Single-oracle and query-free `Partrec` combinator helpers -/

section WTTOperatorsHelpers

private theorem exists_isQueryFree_of_natPartrec {f : ℕ →. ℕ} (hf : Nat.Partrec f) :
    ∃ c : Code, Code.IsQueryFree c ∧ ∀ O : ℕ →. ℕ, Code.eval O c = f := by
  induction hf with
  | zero => exact ⟨.zero, Code.isQueryFree_zero, fun _ ↦ funext Code.eval_zero⟩
  | succ => exact ⟨.succ, Code.isQueryFree_succ, fun _ ↦ funext Code.eval_succ⟩
  | left => exact ⟨.left, Code.isQueryFree_left, fun _ ↦ funext Code.eval_left⟩
  | right => exact ⟨.right, Code.isQueryFree_right, fun _ ↦ funext Code.eval_right⟩
  | pair _ _ ihf ihg =>
    obtain ⟨cf, hqf, hf'⟩ := ihf; obtain ⟨cg, hqg, hg'⟩ := ihg
    exact ⟨.pair cf cg, Code.isQueryFree_pair.2 ⟨hqf, hqg⟩,
      fun O ↦ funext fun _ ↦ by simp [hf' O, hg' O]⟩
  | comp _ _ ihf ihg =>
    obtain ⟨cf, hqf, hf'⟩ := ihf; obtain ⟨cg, hqg, hg'⟩ := ihg
    exact ⟨.comp cf cg, Code.isQueryFree_comp.2 ⟨hqf, hqg⟩,
      fun O ↦ funext fun _ ↦ by simp [hf' O, hg' O]⟩
  | prec _ _ ihf ihg =>
    obtain ⟨cf, hqf, hf'⟩ := ihf; obtain ⟨cg, hqg, hg'⟩ := ihg
    refine ⟨.prec cf cg, Code.isQueryFree_prec.2 ⟨hqf, hqg⟩, fun O ↦ funext fun n ↦ ?_⟩
    rw [← Nat.pair_unpair n]; generalize n.unpair.1 = a, n.unpair.2 = m
    induction m with
    | zero => simp [Nat.unpaired, hf' O]
    | succ m ihm => rw [Code.eval_prec_succ, ihm]; simp [Nat.unpaired, hg' O]
  | rfind _ ihf =>
    obtain ⟨cf, hqf, hf'⟩ := ihf
    exact ⟨.comp (.rfind' cf) (.pair (.pair .left .right) .zero), by simp [hqf],
      fun O ↦ funext fun _ ↦ by simp [Seq.seq, Part.map_id', hf' O]⟩

private theorem evalHalt_of_isQueryFree {c : Code} (hc : Code.IsQueryFree c) (O : ℕ →. ℕ) (n : ℕ) :
    Code.evalHalt O c n = (Code.eval O c n).map fun y ↦ ⟨y, 0⟩ := by
  ext d; rw [Part.mem_map_iff]; constructor
  · intro hd; obtain ⟨k, hk⟩ := Code.mem_evalHalt_iff.1 hd
    exact ⟨d.output, Code.output_mem_eval hd, Code.Halt.ext rfl (hc.use_eq_zero_of_evaln hk).symm⟩
  · rintro ⟨y, hy, rfl⟩
    rw [← Code.map_output_evalHalt, Part.mem_map_iff] at hy
    obtain ⟨d', hd', rfl⟩ := hy; obtain ⟨k, hk⟩ := Code.mem_evalHalt_iff.1 hd'
    have hd_eq : (⟨d'.output, 0⟩ : Code.Halt) = d' :=
      Code.Halt.ext rfl (hc.use_eq_zero_of_evaln hk).symm
    exact hd_eq.symm ▸ hd'

private theorem exists_code_evalHalt_of_partrec {f : ℕ →. ℕ} (hf : Partrec f) :
    ∃ c : Code, ∀ (O : ℕ →. ℕ) (n : ℕ), Code.evalHalt O c n = (f n).map fun y ↦ ⟨y, 0⟩ := by
  obtain ⟨c, hqf, heval⟩ := exists_isQueryFree_of_natPartrec (Partrec.nat_iff.1 hf)
  exact ⟨c, fun O n ↦ by rw [evalHalt_of_isQueryFree hqf O n, heval O]⟩

private theorem exists_code_evalHalt_of_computable {g : ℕ → ℕ} (hg : Computable g) :
    ∃ c : Code, ∀ (O : ℕ →. ℕ) (n : ℕ), Code.evalHalt O c n = Part.some ⟨g n, 0⟩ := by
  obtain ⟨c, hc⟩ := exists_code_evalHalt_of_partrec hg.partrec
  exact ⟨c, fun O n ↦ by simpa using hc O n⟩

private theorem evalHalt_prec_zero (O : ℕ →. ℕ) (cf cg : Code) (a : ℕ) :
    Code.evalHalt O (.prec cf cg) (Nat.pair a 0) = Code.evalHalt O cf a := by
  ext d; simp only [Code.mem_evalHalt_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ⟨max (Nat.pair a 0) k + 1,
    Code.evaln_succ_prec_zero_eq_some.2 ⟨le_max_left _ _, Code.evaln_mono (by omega) hk⟩⟩⟩
  rcases k with _ | k; · simp at hk
  exact ⟨k + 1, (Code.evaln_succ_prec_zero_eq_some.1 hk).2⟩

private theorem evalHalt_prec_succ (O : ℕ →. ℕ) (cf cg : Code) (a y : ℕ) :
    Code.evalHalt O (.prec cf cg) (Nat.pair a (y + 1)) =
      (Code.evalHalt O (.prec cf cg) (Nat.pair a y)).bind fun di ↦
        (Code.evalHalt O cg (Nat.pair a (Nat.pair y di.output))).map fun d' ↦
          ⟨d'.output, max di.use d'.use⟩ := by
  ext d; simp only [Code.mem_evalHalt_iff, Part.mem_bind_iff, Part.mem_map_iff]; constructor
  · rintro ⟨_ | k, hk⟩; · simp at hk
    obtain ⟨-, di, d', hdi, hd', rfl⟩ := Code.evaln_succ_prec_succ_eq_some.1 hk
    exact ⟨di, ⟨k, hdi⟩, d', ⟨k + 1, hd'⟩, rfl⟩
  · rintro ⟨di, ⟨k₁, hdi⟩, d', ⟨k₂, hd'⟩, rfl⟩
    exact ⟨max (Nat.pair a (y + 1)) (max k₁ k₂) + 1, Code.evaln_succ_prec_succ_eq_some.2
      ⟨le_max_left _ _, di, d', Code.evaln_mono (by omega) hdi,
        Code.evaln_mono (by omega) hd', rfl⟩⟩

private def guardCode (c : Code) : Code := .prec .zero (.comp c .left)

private lemma evalHalt_guardCode_zero (O : ℕ →. ℕ) (c : Code) (x : ℕ) :
    Code.evalHalt O (guardCode c) (Nat.pair x 0) = Part.some ⟨0, 0⟩ := by
  simp [guardCode, evalHalt_prec_zero]

private lemma evalHalt_guardCode_one (O : ℕ →. ℕ) (c : Code) (x : ℕ) :
    Code.evalHalt O (guardCode c) (Nat.pair x 1) = Code.evalHalt O c x := by
  rw [guardCode, evalHalt_prec_succ, evalHalt_prec_zero]; simp [Part.map_id']

private lemma evalHalt_comp_cAdd {O : ℕ →. ℕ} {cAdd cf cg : Code} {n : ℕ}
    (hcAdd : ∀ p, Code.evalHalt O cAdd p = Part.some ⟨p.unpair.1 + p.unpair.2, 0⟩) :
    Code.evalHalt O (.comp cAdd (.pair cf cg)) n = (Code.evalHalt O cf n).bind fun df ↦
      (Code.evalHalt O cg n).map fun dg ↦ ⟨df.output + dg.output, max df.use dg.use⟩ := by
  rw [Code.evalHalt_comp, Code.evalHalt_pair, Part.bind_assoc]
  refine congrArg (Part.bind (Code.evalHalt O cf n)) (funext fun df ↦ ?_)
  rw [Part.bind_map]; simp [hcAdd, Part.bind_some_eq_map]

private theorem exists_branchCode (c₀ c₁ : Code) : ∃ cb : Code, ∀ (O : ℕ →. ℕ) (x : ℕ) (b : Bool),
    Code.evalHalt O cb (Nat.pair x (cond b 1 0)) =
      if b then Code.evalHalt O c₁ x else Code.evalHalt O c₀ x := by
  obtain ⟨cAdd, hcAdd⟩ := exists_code_evalHalt_of_computable (g := fun p ↦ p.unpair.1 + p.unpair.2)
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.unpair)
      (Primrec.snd.comp Primrec.unpair)).to_comp
  obtain ⟨cFlip, hcFlip⟩ := exists_code_evalHalt_of_computable
    (g := fun p ↦ Nat.pair p.unpair.1 (1 - p.unpair.2)) (Primrec₂.natPair.comp
      (Primrec.fst.comp Primrec.unpair)
      (Primrec.nat_sub.comp (Primrec.const 1) (Primrec.snd.comp Primrec.unpair))).to_comp
  refine ⟨.comp cAdd (.pair (.comp (guardCode c₀) cFlip) (guardCode c₁)), fun O x b ↦ ?_⟩
  rw [evalHalt_comp_cAdd (hcAdd O), Code.evalHalt_comp, hcFlip, Part.bind_some]
  cases b
  · dsimp only [Bool.cond_false]
    rw [Nat.unpair_pair, show 1 - 0 = 1 from rfl, evalHalt_guardCode_one, evalHalt_guardCode_zero]
    simp [Part.map_id', Part.bind_some_eq_map]
  · dsimp only [Bool.cond_true]
    rw [Nat.unpair_pair, show 1 - 1 = 0 from rfl, evalHalt_guardCode_zero, evalHalt_guardCode_one]
    simp [Part.map_id']

private theorem exists_collectPrefixCode : ∃ cpfx : Code, ∀ (O : ℕ → ℕ) (L : ℕ),
    Code.evalHalt (O : ℕ →. ℕ) cpfx (Nat.pair 0 L) =
      Part.some ⟨encode ((List.range L).map O), L⟩ := by
  obtain ⟨cs, hcs⟩ := exists_code_evalHalt_of_computable
    (g := fun m ↦ encode (ofNat (List ℕ) m.unpair.1 ++ [m.unpair.2]))
    (Primrec.encode.comp <| Primrec.list_append.comp
      ((Primrec.ofNat (List ℕ)).comp (Primrec.fst.comp Primrec.unpair))
      (Primrec.list_cons.comp (Primrec.snd.comp Primrec.unpair) (Primrec.const []))).to_comp
  refine ⟨.prec .zero (.comp cs (.pair (.comp .right .right) (.comp .oracle (.comp .left .right)))),
    fun O L ↦ ?_⟩
  induction L with
  | zero => simp [evalHalt_prec_zero]
  | succ L ih => rw [evalHalt_prec_succ, ih]; simp [hcs, List.range_succ]

private def haltsAllBitCodesWTT (c : Code) (n k : ℕ) : Bool :=
  (List.range (2 ^ k)).all fun m ↦
    (Code.evaln (fun z ↦ some (if z ∈ Finset.equivBitIndices m then 1 else 0)) k c n).isSome

private lemma computable₂_haltsAllBitCodesWTT (c : Code) : Computable₂ (haltsAllBitCodesWTT c) := by
  have hstep : ComputableIn₂ (∅ : Set (ℕ →. ℕ)) (fun (p : ℕ × ℕ) (i : ℕ) ↦
      (Code.evaln (fun z ↦ some (if z ∈ Finset.equivBitIndices ((List.range (2 ^ p.2)).getD i 0)
        then 1 else 0)) p.2 c p.1).isSome) :=
    (Primrec.option_isSome.comp <| Code.primrec_evaln_equivBitIndices.comp <|
      ((Primrec.list_getD 0).comp (Primrec.list_range.comp (Primrec.nat_pow.comp (Primrec.const 2)
        (Primrec.snd.comp Primrec.fst))) Primrec.snd).pair <| (Primrec.snd.comp Primrec.fst).pair <|
        (Primrec.const c).pair (Primrec.fst.comp Primrec.fst)).computableIn
  have hpow : ComputableIn (∅ : Set (ℕ →. ℕ)) (fun p : ℕ × ℕ ↦ 2 ^ p.2) :=
    (Primrec.nat_pow.comp (Primrec.const 2) Primrec.snd).computableIn
  have hmap : Computable (fun p : ℕ × ℕ ↦ (List.range (2 ^ p.2)).map fun m ↦ (Code.evaln
      (fun z ↦ some (if z ∈ Finset.equivBitIndices m then 1 else 0)) p.2 c p.1).isSome) :=
    recursiveIn_empty_iff.1 (((ComputableIn₂.list_range_map hstep).comp
      (ComputableIn.id.pair hpow)).of_eq fun p ↦ congrArg Part.some (List.ext_getElem (by simp)
      fun i _ h₂ ↦ by simp [List.getD_eq_getElem?_getD, show i < 2 ^ p.2 by simpa using h₂]))
  have hall : Primrec (fun l : List Bool ↦ l.all id) :=
    (Primrec.list_foldr Primrec.id (Primrec.const true)
      (Primrec.and.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
      fun l ↦ by induction l with | nil => rfl | cons _ _ ih => simp [← ih]
  exact (hall.to_comp.comp hmap).of_eq fun ⟨_, _⟩ ↦ by
    dsimp only [Function.uncurry, haltsAllBitCodesWTT]; rw [List.all_map]; rfl

private def simStep (c : Code) (p : List ℕ × ℕ) : Part ℕ :=
  (Nat.rfind fun k ↦ Part.some (Code.evaln (fun z ↦ p.1[z]?) k c p.2).isSome).map fun k ↦
    ((Code.evaln (fun z ↦ p.1[z]?) k c p.2).map Code.Halt.output).getD 0

private lemma partrec_simStep (c : Code) : Partrec (simStep c) := by
  have hrun : Primrec (fun q : (List ℕ × ℕ) × ℕ ↦ Code.evaln (fun z ↦ q.1.1[z]?) q.2 c q.1.2) :=
    Code.primrec_evaln_list.comp <| (Primrec.fst.comp Primrec.fst).pair <|
      Primrec.snd.pair <| (Primrec.const c).pair (Primrec.snd.comp Primrec.fst)
  exact (Partrec.rfind (Primrec.option_isSome.comp hrun).to_comp.to₂.partrec₂).map
    (Primrec.option_getD.comp
      (Primrec.option_map hrun (Code.Halt.primrec_output.comp Primrec.snd).to₂)
      (Primrec.const 0)).to_comp.to₂

private lemma simStep_eq_some {c : Code} {u : ℕ → ℕ} {Z W : ℕ → Bool}
    (hW : W ∈ wttPartialFunctional c u Z) {U x : ℕ} (hx : u x ≤ U) :
    simStep c ((List.range U).map (fun z ↦ cond (Z z) 1 0), x) = Part.some (cond (W x) 1 0) := by
  let L : List ℕ := (List.range U).map fun z ↦ cond (Z z) 1 0
  obtain ⟨d, hd, hout, huse⟩ := (mem_wttPartialFunctional_iff.1 hW) x
  obtain ⟨k₀, hk₀⟩ := Code.mem_evalHalt_oracle_iff.1 hd
  have hk₀L : Code.evaln (fun z ↦ L[z]?) k₀ c x = some d := Code.evaln_eq_some_of_eqOn hk₀
    fun z hz ↦ by
      have hzU : z < U := (Set.mem_Iio.1 hz).trans_le (huse.trans hx)
      dsimp only [L]
      rw [setAnswers_cantorToSet_eq Z, List.getElem?_map, List.getElem?_range hzU, Option.map_some]
  have hex : ∃ k, (Code.evaln (fun z ↦ L[z]?) k c x).isSome = true := ⟨k₀, by simp [hk₀L]⟩
  have hrfind : (Nat.rfind fun k ↦ Part.some (Code.evaln (fun z ↦ L[z]?) k c x).isSome) =
      Part.some (Nat.find hex) :=
    Part.eq_some_iff.2 (Nat.mem_rfind.2 ⟨Part.mem_some_iff.2 (Nat.find_spec hex).symm,
      fun {_} hm ↦ Part.mem_some_iff.2 (Bool.eq_false_iff.2 (Nat.find_min hex hm)).symm⟩)
  obtain ⟨d₁, hd₁⟩ := Option.isSome_iff_exists.1 (Nat.find_spec hex)
  dsimp only [simStep, L]
  rw [hrfind, Part.map_some, hd₁, Code.evaln_unique hd₁ hk₀L, Option.map_some, Option.getD_some,
    hout]

private def simLayer (c : Code) (p : List ℕ × ℕ) : Part (List ℕ) :=
  Nat.rec (Part.some [])
    (fun k IH ↦ IH.bind fun acc ↦ (simStep c (p.1, k)).map fun y ↦ acc ++ [y]) p.2

private lemma partrec_simLayer (c : Code) : Partrec (simLayer c) :=
  Partrec.nat_rec Computable.snd (Computable.const []).partrec
    ((((partrec_simStep c).comp
      ((Computable.fst.comp Computable.fst).pair (Computable.fst.comp Computable.snd))).map
      (Computable.list_append.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))
        (Computable.list_cons.comp Computable.snd (Computable.const []))).to₂).to₂)

private lemma simLayer_eq_some {c : Code} {u : ℕ → ℕ} {Z W : ℕ → Bool}
    (hW : W ∈ wttPartialFunctional c u Z) {U nextU : ℕ} (hU : ∀ k < nextU, u k ≤ U) :
    simLayer c ((List.range U).map (fun z ↦ cond (Z z) 1 0), nextU) =
      Part.some ((List.range nextU).map fun z ↦ cond (W z) 1 0) := by
  induction nextU with
  | zero => rfl
  | succ nextU ih =>
    change (simLayer c ((List.range U).map (fun z ↦ cond (Z z) 1 0), nextU)).bind
      (fun acc ↦ (simStep c ((List.range U).map (fun z ↦ cond (Z z) 1 0), nextU)).map
        fun y ↦ acc ++ [y]) = _
    rw [ih fun k hk ↦ hU k (Nat.lt_succ_of_lt hk), Part.bind_some,
      simStep_eq_some hW (hU nextU (Nat.lt_succ_self nextU))]; simp [List.range_succ]

end WTTOperatorsHelpers

/-! ### Total-functional inclusion and closure operations on `wttPartialFunctional` -/

/-- Every total computable functional `Φ : (ℕ → Bool) → (ℕ → Bool)` coincides with
`wttPartialFunctional c u` (`PFun.lift Φ`) for some program `c` and computable use bound `u`. -/
theorem IsTTFunctional.exists_wttPartialFunctional {Φ : (ℕ → Bool) → (ℕ → Bool)}
    (hΦ : IsTTFunctional Φ) :
    ∃ (c : Code) (u : ℕ → ℕ), Computable u ∧ wttPartialFunctional c u = PFun.lift Φ := by
  obtain ⟨c, hc⟩ := isTTFunctional_iff.1 hΦ
  have hTT : IsTTCode c := isTTCode_iff.2 fun Y n ↦ ⟨Φ Y n, hc Y n⟩
  have hset (m : ℕ) : Code.setAnswers (Finset.equivBitIndices m) =
      fun z ↦ some (if z ∈ Finset.equivBitIndices m then 1 else 0) := by
    funext z; simp [Code.setAnswers_apply, Set.indicator_apply]
  have hex : ∀ n : ℕ, ∃ k : ℕ, haltsAllBitCodesWTT c n k = true := fun n ↦ by
    obtain ⟨k, hk⟩ := (Code.forall_dom_eval_oracle_iff_exists_uniform_fuel (c := c) (x := n)).1
      fun A ↦ hTT.dom_oracle A n
    exact ⟨k, List.all_eq_true.2 fun m hm ↦ hset m ▸ hk m (List.mem_range.1 hm)⟩
  let u : ℕ → ℕ := fun n ↦ Nat.find (hex n)
  have hu : Computable u := (Partrec.rfind (computable₂_haltsAllBitCodesWTT c).partrec₂).of_eq_tot
    fun n ↦ Nat.mem_rfind.2 ⟨Part.mem_some_iff.2 (Nat.find_spec (hex n)).symm,
      fun {_} hk ↦ Part.mem_some_iff.2 (Bool.eq_false_iff.2 (Nat.find_min (hex n) hk)).symm⟩
  refine ⟨c, u, hu, funext fun Y ↦ Part.eq_some_iff.2
    (mem_wttPartialFunctional_iff.2 fun n ↦ ?_)⟩
  have hall : ∀ m < 2 ^ u n,
      (Code.evaln (Code.setAnswers (Finset.equivBitIndices m)) (u n) c n).isSome := fun m hm ↦ by
    rw [hset m]; exact List.all_eq_true.1 (Nat.find_spec (hex n)) m (List.mem_range.2 hm)
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1
    ((Code.forall_setAnswers_isSome_iff_forall_lt_two_pow.2 hall) (cantorToSet Y))
  have hd_halt : d ∈ Code.evalHalt (cantorToSet Y).oracle c n :=
    Code.mem_evalHalt_oracle_iff.2 ⟨u n, hd⟩
  exact ⟨d, hd_halt, Part.mem_unique (Code.output_mem_eval hd_halt) (hc Y n), Code.evaln_use_le hd⟩

/-- **Composition of bounded-use partial functionals**. -/
theorem exists_wttPartialFunctional_comp {c₁ c₂ : Code} {u₁ u₂ : ℕ → ℕ}
    (hu₁ : Computable u₁) (hu₂ : Computable u₂) :
    ∃ (c₃ : Code) (u₃ : ℕ → ℕ), Computable u₃ ∧ ∀ ⦃Y B A : ℕ → Bool⦄,
      B ∈ wttPartialFunctional c₂ u₂ Y → A ∈ wttPartialFunctional c₁ u₁ B →
        A ∈ wttPartialFunctional c₃ u₃ Y := by
  obtain ⟨u₁', hu₁', _, hle₁⟩ := exists_monotone_ge_of_computable hu₁
  obtain ⟨u₂', hu₂', hmono₂, hle₂⟩ := exists_monotone_ge_of_computable hu₂
  refine ⟨Code.substOracle c₁ c₂, fun n ↦ u₂' (u₁' n), hu₂'.comp hu₁', fun Y B A hB hA ↦ ?_⟩
  have hB' := wttPartialFunctional_mono_use hle₂ hB
  have hA' := wttPartialFunctional_mono_use hle₁ hA
  refine mem_wttPartialFunctional_iff.2 fun n ↦ ?_
  obtain ⟨r, hr, hrout, hruse⟩ := (mem_wttPartialFunctional_iff.1 hA') n
  obtain ⟨k, hk⟩ := Code.mem_evalHalt_iff.1 hr
  obtain ⟨k', r', hk', hout', huse'⟩ := Code.exists_evaln_substOracle_of_evaln
    (σ := Code.partAnswers (cantorToSet Y).oracle) (B := u₂' (u₁' n)) hk fun z hz y hy ↦ by
      obtain ⟨rz, hrz, hrzout, hrzuse⟩ := (mem_wttPartialFunctional_iff.1 hB') z
      obtain ⟨kz, hkz⟩ := Code.mem_evalHalt_iff.1 hrz
      have hy_mem := Code.partAnswers_eq_some_iff.1 hy
      rw [oracle_cantorToSet_eq B, PFun.coe_val, Part.mem_some_iff] at hy_mem
      exact ⟨kz, rz, hkz, hrzout.trans hy_mem.symm,
        hrzuse.trans (hmono₂ ((Nat.le_of_lt hz).trans hruse))⟩
  exact ⟨r', Code.mem_evalHalt_iff.2 ⟨k', hk'⟩, hout'.trans hrout, huse'⟩

/-- **Parity join (`cantorJoin`) of bounded-use partial functionals**, with domain
intersection `(wttPartialFunctional c₃ u₃).Dom = Dom₁ ∩ Dom₂`. -/
theorem exists_wttPartialFunctional_cantorJoin_dom {c₁ c₂ : Code} {u₁ u₂ : ℕ → ℕ}
    (hu₁ : Computable u₁) (hu₂ : Computable u₂) :
    ∃ (c₃ : Code) (u₃ : ℕ → ℕ), Computable u₃ ∧ (wttPartialFunctional c₃ u₃).Dom =
        (wttPartialFunctional c₁ u₁).Dom ∩ (wttPartialFunctional c₂ u₂).Dom ∧
      ∀ ⦃Y A B : ℕ → Bool⦄, A ∈ wttPartialFunctional c₁ u₁ Y →
        B ∈ wttPartialFunctional c₂ u₂ Y → cantorJoin A B ∈ wttPartialFunctional c₃ u₃ Y := by
  obtain ⟨cb, hcb⟩ := exists_branchCode c₁ c₂
  obtain ⟨cDiv, hcDiv⟩ := exists_code_evalHalt_of_computable
    (g := fun n ↦ Nat.pair n.div2 (cond n.bodd 1 0)) (Primrec₂.natPair.to_comp.comp
      Computable.nat_div2 (Computable.cond Computable.nat_bodd
        (Computable.const 1) (Computable.const 0)))
  let c₃ : Code := .comp cb cDiv
  let u₃ : ℕ → ℕ := fun n ↦ bif n.bodd then u₂ n.div2 else u₁ n.div2
  have hu₃ : Computable u₃ := Computable.cond Computable.nat_bodd (hu₂.comp Computable.nat_div2)
    (hu₁.comp Computable.nat_div2)
  have heval (Y : ℕ → Bool) (n : ℕ) : Code.evalHalt (cantorToSet Y).oracle c₃ n =
      if n.bodd then Code.evalHalt (cantorToSet Y).oracle c₂ n.div2
      else Code.evalHalt (cantorToSet Y).oracle c₁ n.div2 := by
    dsimp only [c₃]; rw [Code.evalHalt_comp, hcDiv, Part.bind_some]; dsimp only; rw [hcb]
    simp [Part.map_id']
  have hiff (Y : ℕ → Bool) (n : ℕ) : IsWTTHaltAt c₃ u₃ Y n ↔
      if n.bodd then IsWTTHaltAt c₂ u₂ Y n.div2 else IsWTTHaltAt c₁ u₁ Y n.div2 := by
    rw [isWTTHaltAt_iff, heval Y n]; dsimp only [u₃]; cases n.bodd
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.cond_false, ← isWTTHaltAt_iff]
    · simp only [↓reduceIte, Bool.cond_true, ← isWTTHaltAt_iff]
  refine ⟨c₃, u₃, hu₃, ?_, fun Y A B hA hB ↦ mem_wttPartialFunctional_iff.2 fun n ↦ ?_⟩
  · ext Y; simp only [dom_wttPartialFunctional, Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨fun h ↦ ⟨fun m ↦ ?_, fun m ↦ ?_⟩, fun ⟨h₁, h₂⟩ n ↦ ?_⟩
    · simpa [Nat.bodd_mul, show (2 * m).div2 = m by rw [Nat.div2_val]; omega] using
        (hiff Y (2 * m)).1 (h (2 * m))
    · simpa [Nat.bodd_add, Nat.bodd_mul, Nat.bodd_one,
        show (2 * m + 1).div2 = m by rw [Nat.div2_val]; omega] using
        (hiff Y (2 * m + 1)).1 (h (2 * m + 1))
    · rw [hiff Y n]; split_ifs
      · exact h₂ n.div2
      · exact h₁ n.div2
  · rw [heval Y n, cantorJoin_def]; dsimp only [u₃]; cases hb : n.bodd
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.cond_false]
      exact (mem_wttPartialFunctional_iff.1 hA) n.div2
    · simp only [↓reduceIte, Bool.cond_true]; exact (mem_wttPartialFunctional_iff.1 hB) n.div2

/-- **Pairing (`cantorJoin`) of bounded-use partial functionals**. -/
theorem exists_wttPartialFunctional_cantorJoin {c₁ c₂ : Code} {u₁ u₂ : ℕ → ℕ}
    (hu₁ : Computable u₁) (hu₂ : Computable u₂) :
    ∃ (c₃ : Code) (u₃ : ℕ → ℕ), Computable u₃ ∧ ∀ ⦃Y A B : ℕ → Bool⦄,
      A ∈ wttPartialFunctional c₁ u₁ Y → B ∈ wttPartialFunctional c₂ u₂ Y →
        cantorJoin A B ∈ wttPartialFunctional c₃ u₃ Y :=
  let ⟨c₃, u₃, hu₃, _, hjoin⟩ := exists_wttPartialFunctional_cantorJoin_dom hu₁ hu₂
  ⟨c₃, u₃, hu₃, hjoin⟩

/-- **Single-bit case distinction for bounded-use partial functionals** on `Y j`. -/
theorem exists_wttPartialFunctional_cases (j : ℕ) {c₀ c₁ : Code} {u₀ u₁ : ℕ → ℕ}
    (hu₀ : Computable u₀) (hu₁ : Computable u₁) :
    ∃ (c₃ : Code) (u₃ : ℕ → ℕ), Computable u₃ ∧ ∀ ⦃Y A : ℕ → Bool⦄,
      ((Y j = false ∧ A ∈ wttPartialFunctional c₀ u₀ Y) ∨
        (Y j = true ∧ A ∈ wttPartialFunctional c₁ u₁ Y)) → A ∈ wttPartialFunctional c₃ u₃ Y := by
  obtain ⟨cb, hcb⟩ := exists_branchCode c₀ c₁
  obtain ⟨cId, hcId⟩ := exists_code_evalHalt_of_computable (g := id) Computable.id
  obtain ⟨cJ, hcJ⟩ := exists_code_evalHalt_of_computable (g := fun _ ↦ j) (Computable.const j)
  let c₃ : Code := .comp cb (.pair cId (.comp .oracle cJ))
  let u₃ : ℕ → ℕ := fun n ↦ max (j + 1) (max (u₀ n) (u₁ n))
  have hu₃ : Computable u₃ := Primrec.nat_max.to_comp.comp (Computable.const (j + 1))
    (Primrec.nat_max.to_comp.comp hu₀ hu₁)
  refine ⟨c₃, u₃, hu₃, fun Y A hYA ↦ mem_wttPartialFunctional_iff.2 fun n ↦ ?_⟩
  have hqj : Code.evalHalt (cantorToSet Y).oracle (.comp .oracle cJ) n =
      Part.some ⟨cond (Y j) 1 0, j + 1⟩ := by
    rw [Code.evalHalt_comp, hcJ, Part.bind_some, Code.evalHalt_oracle, oracle_cantorToSet_eq Y]
    simp
  have heval : Code.evalHalt (cantorToSet Y).oracle c₃ n =
      ((if Y j then Code.evalHalt (cantorToSet Y).oracle c₁ n
        else Code.evalHalt (cantorToSet Y).oracle c₀ n)).map fun d ↦
          ⟨d.output, max (j + 1) d.use⟩ := by
    dsimp only [c₃]
    rw [Code.evalHalt_comp, Code.evalHalt_pair, hcId, hqj, Part.bind_some, Part.map_some,
      Part.bind_some]
    dsimp only [id_eq]; rw [Nat.zero_max, hcb]
  rcases hYA with ⟨hYj, hA⟩ | ⟨hYj, hA⟩
  · obtain ⟨d, hd, hout, huse⟩ := (mem_wttPartialFunctional_iff.1 hA) n
    have hmem : (⟨d.output, max (j + 1) d.use⟩ : Code.Halt) ∈
        Code.evalHalt (cantorToSet Y).oracle c₃ n := by
      simp only [heval, hYj, Bool.false_eq_true, ↓reduceIte, Part.mem_map_iff]; exact ⟨d, hd, rfl⟩
    exact ⟨_, hmem, hout,
      max_le (le_max_left _ _) (huse.trans ((le_max_left _ _).trans (le_max_right _ _)))⟩
  · obtain ⟨d, hd, hout, huse⟩ := (mem_wttPartialFunctional_iff.1 hA) n
    have hmem : (⟨d.output, max (j + 1) d.use⟩ : Code.Halt) ∈
        Code.evalHalt (cantorToSet Y).oracle c₃ n := by
      simp only [heval, hYj, ↓reduceIte, Part.mem_map_iff]; exact ⟨d, hd, rfl⟩
    exact ⟨_, hmem, hout,
      max_le (le_max_left _ _) (huse.trans ((le_max_right _ _).trans (le_max_right _ _)))⟩

/-- **Uniform iteration at coordinate `j` for bounded-use partial functionals**. -/
theorem exists_wttPartialFunctional_iterate (j : ℕ) {c₁ c₂ : Code} {u₁ u₂ : ℕ → ℕ}
    (hu₁ : Computable u₁) (hu₂ : Computable u₂) :
    ∃ (c₃ : Code) (u₃ : ℕ → ℕ), Computable u₃ ∧ ∀ ⦃Y : ℕ → Bool⦄ (seq vals : ℕ → (ℕ → Bool)),
      seq 0 = Y → (∀ m, seq (m + 1) ∈ wttPartialFunctional c₁ u₁ (seq m)) →
        (∀ m, vals m ∈ wttPartialFunctional c₂ u₂ (seq m)) →
        (fun m ↦ vals m j) ∈ wttPartialFunctional c₃ u₃ Y := by
  obtain ⟨u₁', hu₁', hmono₁, hle₁⟩ := exists_monotone_ge_of_computable hu₁
  let stepB : ℕ → ℕ := fun ℓ ↦ max ℓ (u₁' ℓ)
  have hstepB : Computable stepB := Primrec.nat_max.to_comp.comp Computable.id hu₁'
  let U₀ : ℕ := u₂ j; let u₃ : ℕ → ℕ := fun m ↦ stepB^[m] U₀
  have hu₃ : Computable u₃ := (Computable.nat_rec Computable.id (hu₂.comp (Computable.const j))
    (hstepB.comp (Computable.snd.comp Computable.snd)).to₂).of_eq fun m ↦ by
      dsimp only [id_eq, Function.comp_apply]
      induction m with
      | zero => rfl
      | succ _ ih => dsimp only [u₃] at ih ⊢; rw [Function.iterate_succ_apply', ← ih]
  let simOrbit : ℕ × List ℕ →. List ℕ := fun p ↦ Nat.rec (motive := fun _ ↦ Part (List ℕ))
    (Part.some p.2) (fun t IH ↦ IH.bind fun cur ↦ simLayer c₁ (cur, u₃ (p.1 - (t + 1)))) p.1
  have hsimOrbit : Partrec simOrbit := Partrec.nat_rec Computable.fst Computable.snd.partrec
    ((partrec_simLayer c₁).comp ((Computable.snd.comp Computable.snd).pair
      (hu₃.comp (Primrec.nat_sub.to_comp.comp (Computable.fst.comp Computable.fst)
        (Computable.succ.comp (Computable.fst.comp Computable.snd)))))).to₂
  let simFinal : ℕ →. ℕ := fun p ↦
    (simOrbit (p.unpair.1, ofNat (List ℕ) p.unpair.2)).bind fun Lm ↦ simStep c₂ (Lm, j)
  have hsimFinal : Partrec simFinal := Partrec.bind
    (hsimOrbit.comp ((Primrec.fst.comp Primrec.unpair).to_comp.pair
      ((Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp Primrec.unpair)).to_comp))
    ((partrec_simStep c₂).comp (Computable.snd.pair (Computable.const j))).to₂
  obtain ⟨cSim, hcSim⟩ := exists_code_evalHalt_of_partrec hsimFinal
  obtain ⟨cpfx, hcpfx⟩ := exists_collectPrefixCode
  obtain ⟨cArg, hcArg⟩ := exists_code_evalHalt_of_computable
    (g := fun m ↦ Nat.pair 0 (u₃ m)) (Primrec₂.natPair.to_comp.comp (Computable.const 0) hu₃)
  obtain ⟨cId, hcId⟩ := exists_code_evalHalt_of_computable (g := id) Computable.id
  let c₃ : Code := .comp cSim (.pair cId (.comp cpfx cArg))
  refine ⟨c₃, u₃, hu₃, fun Y seq vals hseq0 hseq hvals ↦ mem_wttPartialFunctional_iff.2 fun m ↦ ?_⟩
  let OY : ℕ → ℕ := fun z ↦ cond (Y z) 1 0; let L₀ : List ℕ := (List.range (u₃ m)).map OY
  have hrec : ∀ t ≤ m, Nat.rec (motive := fun _ ↦ Part (List ℕ)) (Part.some L₀)
      (fun s IH ↦ IH.bind fun cur ↦ simLayer c₁ (cur, u₃ (m - (s + 1)))) t =
      Part.some ((List.range (u₃ (m - t))).map fun z ↦ cond (seq t z) 1 0) := by
    intro t ht; induction t with
    | zero => simp [L₀, OY, hseq0]
    | succ t ih =>
      change (Nat.rec (motive := fun _ ↦ Part (List ℕ)) (Part.some L₀)
        (fun s IH ↦ IH.bind fun cur ↦ simLayer c₁ (cur, u₃ (m - (s + 1)))) t).bind
        (fun cur ↦ simLayer c₁ (cur, u₃ (m - (t + 1)))) = _
      rw [ih (Nat.le_of_succ_le ht), Part.bind_some]
      have hstep_u : u₃ (m - t) = stepB (u₃ (m - (t + 1))) := by
        dsimp only [u₃]; rw [show m - t = (m - (t + 1)) + 1 by omega, Function.iterate_succ_apply']
      rw [hstep_u]; exact simLayer_eq_some (wttPartialFunctional_mono_use hle₁ (hseq t)) fun k hk ↦
        (hmono₁ (Nat.le_of_lt hk)).trans (le_max_right _ _)
  have hLm : simOrbit (m, L₀) = Part.some ((List.range U₀).map fun z ↦ cond (seq m z) 1 0) := by
    simpa [simOrbit, u₃] using hrec m le_rfl
  have hfin : simFinal (Nat.pair m (encode L₀)) = Part.some (cond (vals m j) 1 0) := by
    dsimp only [simFinal]; rw [Nat.unpair_pair, ofNat_encode, hLm, Part.bind_some]
    exact simStep_eq_some (hvals m) le_rfl
  have hOY : (cantorToSet Y).oracle = (OY : ℕ →. ℕ) := oracle_cantorToSet_eq Y
  have hpfx : Code.evalHalt (OY : ℕ →. ℕ) (.comp cpfx cArg) m = Part.some ⟨encode L₀, u₃ m⟩ := by
    rw [Code.evalHalt_comp, hcArg, Part.bind_some]; dsimp only; rw [hcpfx OY (u₃ m)]; simp [L₀]
  have hpair : Code.evalHalt (OY : ℕ →. ℕ) (.pair cId (.comp cpfx cArg)) m =
      Part.some ⟨Nat.pair m (encode L₀), u₃ m⟩ := by rw [Code.evalHalt_pair, hcId, hpfx]; simp
  have heval : Code.evalHalt (cantorToSet Y).oracle c₃ m =
      Part.some ⟨cond (vals m j) 1 0, u₃ m⟩ := by
    dsimp only [c₃]; rw [hOY, Code.evalHalt_comp, hpair, Part.bind_some]; dsimp only
    rw [hcSim, hfin]; simp
  exact ⟨⟨cond (vals m j) 1 0, u₃ m⟩, by rw [heval]; exact Part.mem_some _, rfl, le_rfl⟩

/-! ### Weak truth-table reducibility -/

/-- Weak truth-table reducibility $A \le_{\mathrm{wtt}} B$ between subsets of `ℕ`: some
single-oracle program `c` and computable bound `u` compute `setToCantor A` from
`setToCantor B`. -/
def WeakTruthTableReducible (A B : Set ℕ) : Prop :=
  ∃ (c : Code) (u : ℕ → ℕ), Computable u ∧ setToCantor A ∈ wttPartialFunctional c u (setToCantor B)

theorem weakTruthTableReducible_def (A B : Set ℕ) : WeakTruthTableReducible A B =
    ∃ (c : Code) (u : ℕ → ℕ),
      Computable u ∧ setToCantor A ∈ wttPartialFunctional c u (setToCantor B) := by
  rfl

@[grind =] theorem weakTruthTableReducible_iff {A B : Set ℕ} : WeakTruthTableReducible A B ↔
    ∃ (c : Code) (u : ℕ → ℕ),
      Computable u ∧ setToCantor A ∈ wttPartialFunctional c u (setToCantor B) := by
  exact Iff.rfl

/-- Set-oracle characterization of `WeakTruthTableReducible` via `Code.evalHalt`. -/
theorem weakTruthTableReducible_iff_exists_evalHalt {A B : Set ℕ} : WeakTruthTableReducible A B ↔
    ∃ (c : Code) (u : ℕ → ℕ), Computable u ∧
      ∀ n, ∃ d ∈ Code.evalHalt B.oracle c n, d.output = A.indicator 1 n ∧ d.use ≤ u n := by
  simp only [weakTruthTableReducible_iff, mem_wttPartialFunctional_iff, cantorToSet_setToCantor B]
  have hA (n : ℕ) : cond (setToCantor A n) 1 0 = (A.indicator 1 : ℕ → ℕ) n := by
    by_cases hn : n ∈ A <;> simp [hn]
  simp_rw [hA]

/-- Cantor-space characterization of `WeakTruthTableReducible` via `wttPartialFunctional`. -/
theorem weakTruthTableReducible_cantorToSet_iff {X Y : ℕ → Bool} :
    WeakTruthTableReducible (cantorToSet X) (cantorToSet Y) ↔
      ∃ (c : Code) (u : ℕ → ℕ), Computable u ∧ X ∈ wttPartialFunctional c u Y := by
  simp [weakTruthTableReducible_iff]

/-- Every truth-table reduction $A \le_{\mathrm{tt}} B$ induces $A \le_{\mathrm{wtt}} B$. -/
theorem weakTruthTableReducible_of_truthTableReducible {A B : Set ℕ}
    (h : TruthTableReducible A B) : WeakTruthTableReducible A B :=
  let ⟨_, hΦ, hΦB⟩ := truthTableReducible_iff_exists_isTTFunctional.1 h
  let ⟨c, u, hu, heq⟩ := hΦ.exists_wttPartialFunctional
  ⟨c, u, hu, by simp [heq, hΦB]⟩

/-- Every many-one reduction $(x \in A) \le_0 (x \in B)$ induces $A \le_{\mathrm{wtt}} B$. -/
theorem weakTruthTableReducible_of_manyOneReducible {A B : Set ℕ} (h : (· ∈ A) ≤₀ (· ∈ B)) :
    WeakTruthTableReducible A B :=
  weakTruthTableReducible_of_truthTableReducible (ManyOneReducible.truthTableReducible h)

/-- Every one-one reduction $(x \in A) \le_1 (x \in B)$ induces $A \le_{\mathrm{wtt}} B$. -/
theorem weakTruthTableReducible_of_oneOneReducible {A B : Set ℕ} (h : (· ∈ A) ≤₁ (· ∈ B)) :
    WeakTruthTableReducible A B :=
  weakTruthTableReducible_of_truthTableReducible (OneOneReducible.truthTableReducible h)

section WeakTruthTableReducibilityLemmas

variable {A B C : Set ℕ}

/-- Weak truth-table reducibility is reflexive on `Set ℕ`. -/
@[refl] theorem weakTruthTableReducible_refl (A : Set ℕ) : WeakTruthTableReducible A A :=
  weakTruthTableReducible_of_truthTableReducible (truthTableReducible_refl A)

/-- Reflexivity instance for `WeakTruthTableReducible`. -/
instance WeakTruthTableReducible.instStdRefl : Std.Refl WeakTruthTableReducible :=
  ⟨weakTruthTableReducible_refl⟩

/-- Weak truth-table reducibility is transitive via `exists_wttPartialFunctional_comp`. -/
@[trans] theorem WeakTruthTableReducible.trans (hAB : WeakTruthTableReducible A B)
    (hBC : WeakTruthTableReducible B C) : WeakTruthTableReducible A C :=
  let ⟨_, _, hu₁, h₁⟩ := hAB; let ⟨_, _, hu₂, h₂⟩ := hBC
  let ⟨c₃, u₃, hu₃, hcomp⟩ := exists_wttPartialFunctional_comp hu₁ hu₂
  ⟨c₃, u₃, hu₃, hcomp h₂ h₁⟩

/-- Transitivity instance for `WeakTruthTableReducible`. -/
instance WeakTruthTableReducible.instIsTrans : IsTrans (Set ℕ) WeakTruthTableReducible :=
  ⟨fun _ _ _ ↦ WeakTruthTableReducible.trans⟩

/-- Preorder relation instance on `Set ℕ` for `WeakTruthTableReducible`. -/
instance WeakTruthTableReducible.instIsPreorder : IsPreorder (Set ℕ) WeakTruthTableReducible where

/-- Every weak truth-table reduction $A \le_{\mathrm{wtt}} B$ induces `A.oracle ≤ᵀ B.oracle`. -/
theorem WeakTruthTableReducible.turingReducible_oracle (h : WeakTruthTableReducible A B) :
    A.oracle ≤ᵀ B.oracle := by
  obtain ⟨c, _, _, hc⟩ := weakTruthTableReducible_iff_exists_evalHalt.1 h
  refine Code.turingReducible_iff_exists_code.2 ⟨c, funext fun n ↦ ?_⟩
  obtain ⟨_, hd, hout, _⟩ := hc n
  rw [Set.oracle_apply, Part.eq_some_iff]; exact hout ▸ Code.output_mem_eval hd

/-- The complement $A^{\mathrm{c}}$ is weak truth-table reducible to $A$. -/
theorem weakTruthTableReducible_compl (A : Set ℕ) : WeakTruthTableReducible Aᶜ A :=
  weakTruthTableReducible_of_truthTableReducible (truthTableReducible_compl A)

/-- Every computable subset $A \subseteq \mathbb{N}$ is weak truth-table reducible to every $B$. -/
theorem weakTruthTableReducible_of_computablePred (hA : ComputablePred (· ∈ A)) (B : Set ℕ) :
    WeakTruthTableReducible A B :=
  weakTruthTableReducible_of_truthTableReducible (truthTableReducible_of_computablePred hA B)

/-- For every $Z \subseteq \mathbb{N}$, `Z.jump` is not weak truth-table reducible to `Z`. -/
theorem not_jump_weakTruthTableReducible (Z : Set ℕ) : ¬ WeakTruthTableReducible Z.jump Z :=
  fun h ↦ Set.not_jump_turingReducible Z h.turingReducible_oracle

/-- Left projection `A ≤_wtt A.turingJoin B` into the parity join. -/
theorem weakTruthTableReducible_turingJoin_left (A B : Set ℕ) :
    WeakTruthTableReducible A (A.turingJoin B) :=
  weakTruthTableReducible_of_truthTableReducible (truthTableReducible_turingJoin_left A B)

/-- Right projection `B ≤_wtt A.turingJoin B` into the parity join. -/
theorem weakTruthTableReducible_turingJoin_right (A B : Set ℕ) :
    WeakTruthTableReducible B (A.turingJoin B) :=
  weakTruthTableReducible_of_truthTableReducible (truthTableReducible_turingJoin_right A B)

/-- Least-upper-bound property of `Set.turingJoin` for `WeakTruthTableReducible`. -/
theorem turingJoin_weakTruthTableReducible (hA : WeakTruthTableReducible A C)
    (hB : WeakTruthTableReducible B C) : WeakTruthTableReducible (A.turingJoin B) C :=
  let ⟨_, _, hu₁, h₁⟩ := hA; let ⟨_, _, hu₂, h₂⟩ := hB
  let ⟨c₃, u₃, hu₃, hjoin⟩ := exists_wttPartialFunctional_cantorJoin hu₁ hu₂
  ⟨c₃, u₃, hu₃, setToCantor_turingJoin A B ▸ hjoin h₁ h₂⟩

end WeakTruthTableReducibilityLemmas

/-- Weak truth-table equivalence `A ≡_wtt B`, defined as mutual `WeakTruthTableReducible`. -/
@[expose] def WeakTruthTableEquivalent (A B : Set ℕ) : Prop :=
  AntisymmRel WeakTruthTableReducible A B

section WeakTruthTableEquivalenceLemmas

variable {A A' B B' C : Set ℕ}

theorem weakTruthTableEquivalent_def (A B : Set ℕ) :
    WeakTruthTableEquivalent A B = AntisymmRel WeakTruthTableReducible A B := by rfl

@[grind =] theorem weakTruthTableEquivalent_iff :
    WeakTruthTableEquivalent A B ↔ WeakTruthTableReducible A B ∧ WeakTruthTableReducible B A := by
  exact Iff.rfl

@[refl] theorem weakTruthTableEquivalent_refl (A : Set ℕ) : WeakTruthTableEquivalent A A :=
  AntisymmRel.refl WeakTruthTableReducible A

@[symm] theorem WeakTruthTableEquivalent.symm (h : WeakTruthTableEquivalent A B) :
    WeakTruthTableEquivalent B A := AntisymmRel.symm h

@[trans] theorem WeakTruthTableEquivalent.trans (hAB : WeakTruthTableEquivalent A B)
    (hBC : WeakTruthTableEquivalent B C) : WeakTruthTableEquivalent A C :=
  AntisymmRel.trans hAB hBC

/-- Truth-table equivalent sets are weak truth-table equivalent. -/
theorem TruthTableEquivalent.weakTruthTableEquivalent (h : TruthTableEquivalent A B) :
    WeakTruthTableEquivalent A B :=
  ⟨weakTruthTableReducible_of_truthTableReducible h.1,
    weakTruthTableReducible_of_truthTableReducible h.2⟩

/-- Weak truth-table equivalent sets have Turing equivalent characteristic oracles. -/
theorem WeakTruthTableEquivalent.turingEquivalent_oracle (h : WeakTruthTableEquivalent A B) :
    A.oracle ≡ᵀ B.oracle := ⟨h.1.turingReducible_oracle, h.2.turingReducible_oracle⟩

/-- Every subset of `ℕ` is weak truth-table equivalent to its complement. -/
theorem weakTruthTableEquivalent_compl (A : Set ℕ) : WeakTruthTableEquivalent Aᶜ A :=
  (truthTableEquivalent_compl A).weakTruthTableEquivalent

/-- `Set.turingJoin` respects `WeakTruthTableEquivalent` in both arguments. -/
theorem WeakTruthTableEquivalent.turingJoin (hA : WeakTruthTableEquivalent A A')
    (hB : WeakTruthTableEquivalent B B') :
    WeakTruthTableEquivalent (A.turingJoin B) (A'.turingJoin B') :=
  ⟨turingJoin_weakTruthTableReducible (hA.1.trans (weakTruthTableReducible_turingJoin_left A' B'))
      (hB.1.trans (weakTruthTableReducible_turingJoin_right A' B')),
    turingJoin_weakTruthTableReducible (hA.2.trans (weakTruthTableReducible_turingJoin_left A B))
      (hB.2.trans (weakTruthTableReducible_turingJoin_right A B))⟩

end WeakTruthTableEquivalenceLemmas

/-- The type $\mathcal{D}_{\mathrm{wtt}}$ of **weak truth-table degrees** (`Antisymmetrization`). -/
abbrev WeakTruthTableDegree : Type := Antisymmetrization (Set ℕ) WeakTruthTableReducible

namespace WeakTruthTableDegree

variable {A B : Set ℕ} {X Y : ℕ → Bool}

/-- Partial order on `WeakTruthTableDegree` induced by `WeakTruthTableReducible`. -/
instance instPartialOrder : PartialOrder WeakTruthTableDegree where
  le := Quotient.lift₂ WeakTruthTableReducible fun _ _ _ _ h₁ h₂ ↦
    propext ⟨fun h ↦ h₁.2.trans (h.trans h₂.1), fun h ↦ h₁.1.trans (h.trans h₂.2)⟩
  le_refl d := Quotient.inductionOn' d weakTruthTableReducible_refl
  le_trans d₁ d₂ d₃ := Quotient.inductionOn₃' d₁ d₂ d₃ fun _ _ _ ↦ WeakTruthTableReducible.trans
  le_antisymm d₁ d₂ := Quotient.inductionOn₂' d₁ d₂ fun _ _ h₁ h₂ ↦ Quotient.sound' ⟨h₁, h₂⟩

/-- The weak truth-table degree of a subset `A : Set ℕ`. -/
def ofSet (A : Set ℕ) : WeakTruthTableDegree := toAntisymmetrization WeakTruthTableReducible A

theorem ofSet_def (A : Set ℕ) :
    ofSet A = toAntisymmetrization WeakTruthTableReducible A := by rfl

@[elab_as_elim] protected theorem ind {motive : WeakTruthTableDegree → Prop}
    (h : ∀ A : Set ℕ, motive (ofSet A)) (d : WeakTruthTableDegree) : motive d :=
  Quotient.inductionOn' d h

@[simp, grind =] theorem ofSet_le_ofSet_iff :
    ofSet A ≤ ofSet B ↔ WeakTruthTableReducible A B := by exact Iff.rfl

@[simp, grind =] theorem ofSet_eq_ofSet_iff :
    ofSet A = ofSet B ↔ WeakTruthTableEquivalent A B :=
  toAntisymmetrization_eq WeakTruthTableReducible A B

@[simp, grind =] theorem ofSet_compl (A : Set ℕ) : ofSet Aᶜ = ofSet A :=
  ofSet_eq_ofSet_iff.2 (weakTruthTableEquivalent_compl A)

/-- The weak truth-table degree `ofSet (cantorToSet X)` of a Cantor sequence `X : ℕ → Bool`. -/
def ofCantor (X : ℕ → Bool) : WeakTruthTableDegree := ofSet (cantorToSet X)

theorem ofCantor_def (X : ℕ → Bool) : ofCantor X = ofSet (cantorToSet X) := by rfl

@[simp, grind =] theorem ofCantor_setToCantor (A : Set ℕ) :
    ofCantor (setToCantor A) = ofSet A := by
  rw [ofCantor_def, cantorToSet_setToCantor A]

/-- `WeakTruthTableDegree.ofCantor` is surjective onto `WeakTruthTableDegree`. -/
theorem ofCantor_surjective : Function.Surjective ofCantor :=
  fun d ↦ WeakTruthTableDegree.ind (fun A ↦ ⟨setToCantor A, ofCantor_setToCantor A⟩) d

@[simp, grind =] theorem ofCantor_le_ofCantor_iff :
    ofCantor X ≤ ofCantor Y ↔ WeakTruthTableReducible (cantorToSet X) (cantorToSet Y) := by
  exact Iff.rfl

/-- Characterization of `ofCantor X ≤ ofCantor Y` via `wttPartialFunctional`. -/
theorem ofCantor_le_ofCantor_iff_exists_wttPartialFunctional : ofCantor X ≤ ofCantor Y ↔
    ∃ (c : Code) (u : ℕ → ℕ), Computable u ∧ X ∈ wttPartialFunctional c u Y :=
  weakTruthTableReducible_cantorToSet_iff

@[simp, grind =] theorem ofCantor_eq_ofCantor_iff :
    ofCantor X = ofCantor Y ↔ WeakTruthTableEquivalent (cantorToSet X) (cantorToSet Y) :=
  ofSet_eq_ofSet_iff

/-- Upper semilattice structure on `WeakTruthTableDegree` with supremum via `Set.turingJoin`. -/
instance instSemilatticeSup : SemilatticeSup WeakTruthTableDegree where
  sup := Quotient.map₂ Set.turingJoin fun _ _ hA _ _ hB ↦ WeakTruthTableEquivalent.turingJoin hA hB
  le_sup_left a b := Quotient.inductionOn₂' a b weakTruthTableReducible_turingJoin_left
  le_sup_right a b := Quotient.inductionOn₂' a b weakTruthTableReducible_turingJoin_right
  sup_le a b c := Quotient.inductionOn₃' a b c fun _ _ _ ↦ turingJoin_weakTruthTableReducible

@[simp, grind =] theorem ofSet_sup_ofSet (A B : Set ℕ) :
    ofSet A ⊔ ofSet B = ofSet (A.turingJoin B) := by rfl

theorem ofSet_turingJoin (A B : Set ℕ) : ofSet (A.turingJoin B) = ofSet A ⊔ ofSet B := by rfl

@[simp, grind =] theorem ofCantor_cantorJoin (X Y : ℕ → Bool) :
    ofCantor (cantorJoin X Y) = ofCantor X ⊔ ofCantor Y := by
  rw [ofCantor_def, cantorToSet_cantorJoin, ofSet_turingJoin, ← ofCantor_def, ← ofCantor_def]

/-- Least element `⊥ = ofSet ∅` on `WeakTruthTableDegree`, consisting of all computable sets. -/
instance instOrderBot : OrderBot WeakTruthTableDegree where
  bot := ofSet ∅
  bot_le d := WeakTruthTableDegree.ind (fun B ↦ ofSet_le_ofSet_iff.2
    (weakTruthTableReducible_of_computablePred (Set.computablePred_of_finite Set.finite_empty) B)) d

theorem bot_def : (⊥ : WeakTruthTableDegree) = ofSet ∅ := by rfl

@[simp, grind =] theorem ofSet_empty : ofSet ∅ = ⊥ := by rfl

@[simp, grind =] theorem ofCantor_false : ofCantor (fun _ ↦ false) = ⊥ := by
  rw [ofCantor_def, cantorToSet_false, ofSet_empty]

@[simp, grind =] theorem ofSet_eq_bot_iff : ofSet A = ⊥ ↔ ComputablePred (· ∈ A) := by
  rw [eq_bot_iff, bot_def, ofSet_le_ofSet_iff]
  exact ⟨fun h ↦ (Set.turingReducible_empty_iff A).1 h.turingReducible_oracle,
    fun h ↦ weakTruthTableReducible_of_computablePred h ∅⟩

@[simp, grind =] theorem ofCantor_eq_bot_iff : ofCantor X = ⊥ ↔ Computable X := by
  rw [ofCantor_def, ofSet_eq_bot_iff, computable_iff_computablePred_cantorToSet]

/-- Every set `Z : Set ℕ` has weak truth-table degree strictly below its Turing jump `Z.jump`. -/
theorem ofSet_lt_ofSet_jump (Z : Set ℕ) : ofSet Z < ofSet Z.jump :=
  lt_iff_le_not_ge.2 ⟨weakTruthTableReducible_of_oneOneReducible Z.oneOneReducible_jump,
    not_jump_weakTruthTableReducible Z⟩

/-- For every `Z : Set ℕ`, `⊥ < ofSet Z.jump` in `WeakTruthTableDegree`. -/
theorem bot_lt_ofSet_jump (Z : Set ℕ) : ⊥ < ofSet Z.jump := bot_le.trans_lt (ofSet_lt_ofSet_jump Z)

/-- `WeakTruthTableDegree` is nontrivial (`⊥ < ofSet (∅ : Set ℕ).jump`). -/
instance instNontrivial : Nontrivial WeakTruthTableDegree :=
  ⟨⟨⊥, ofSet (∅ : Set ℕ).jump, (bot_lt_ofSet_jump ∅).ne⟩⟩

/-- Prepending any finite binary word `σ : List Bool` preserves the weak truth-table degree. -/
@[simp, grind =] theorem ofCantor_prependWord (σ : List Bool) (X : ℕ → Bool) :
    ofCantor (PiNat.prependWord σ X) = ofCantor X :=
  ofCantor_eq_ofCantor_iff.2 (TruthTableDegree.ofCantor_eq_ofCantor_iff.1
    (TruthTableDegree.ofCantor_prependWord σ X)).weakTruthTableEquivalent

/-- Applying `PiNat.shift` preserves the weak truth-table degree of `X`. -/
@[simp, grind =] theorem ofCantor_shift (X : ℕ → Bool) : ofCantor (PiNat.shift X) = ofCantor X :=
  ofCantor_eq_ofCantor_iff.2 (TruthTableDegree.ofCantor_eq_ofCantor_iff.1
    (TruthTableDegree.ofCantor_shift X)).weakTruthTableEquivalent

/-- For every weak truth-table degree `d`, `{X : ℕ → Bool | ofCantor X ≤ d}` is countable. -/
theorem countable_ofCantor_le (d : WeakTruthTableDegree) :
    {X : ℕ → Bool | ofCantor X ≤ d}.Countable := by
  obtain ⟨Y, rfl⟩ := ofCantor_surjective d
  refine ((countable_turingReducible_le (cantorToSet Y).oracle).preimage
    (Set.oracle_injective.comp cantorSetEquiv.injective)).mono fun X hX ↦ ?_
  simpa using (ofCantor_le_ofCantor_iff.1 hX).turingReducible_oracle

/-- Every weak truth-table equivalence class `ofCantor ⁻¹' {d}` in Cantor space is countable. -/
theorem countable_preimage_ofCantor (d : WeakTruthTableDegree) : (ofCantor ⁻¹' {d}).Countable :=
  (countable_ofCantor_le d).mono fun _ h ↦ le_of_eq h

/-- Every principal ideal `Set.Iic d` in `WeakTruthTableDegree` is countable. -/
theorem countable_Iic (d : WeakTruthTableDegree) :
    (Set.Iic d : Set WeakTruthTableDegree).Countable := by
  refine ((countable_ofCantor_le d).image ofCantor).mono fun c hc ↦ ?_
  obtain ⟨X, rfl⟩ := ofCantor_surjective c; exact ⟨X, hc, rfl⟩

/-- **Countable-family avoidance** for weak truth-table degrees. -/
theorem exists_cantor_not_le_of_countable {S : Set WeakTruthTableDegree} (hS : S.Countable) :
    ∃ X : ℕ → Bool, ∀ d ∈ S, ¬ ofCantor X ≤ d := by
  obtain ⟨F, hF⟩ := Set.countable_iff_exists_subset_range.1
    (hS.biUnion fun d _ ↦ countable_ofCantor_le d)
  refine ⟨fun n ↦ !F n n, fun d hd hle ↦ ?_⟩; obtain ⟨n, hn⟩ := hF (Set.mem_biUnion hd hle)
  have hnn := congrFun hn n; cases hval : F n n <;> simp [hval] at hnn

/-- The poset `WeakTruthTableDegree` is uncountable. -/
instance instUncountable : Uncountable WeakTruthTableDegree :=
  not_countable_iff.1 fun _ ↦ let ⟨X, hX⟩ := exists_cantor_not_le_of_countable Set.countable_univ
    hX (ofCantor X) trivial le_rfl

/-- `WeakTruthTableDegree` has no maximal element. -/
instance instNoMaxOrder : NoMaxOrder WeakTruthTableDegree :=
  ⟨fun d ↦ let ⟨X, hX⟩ := exists_cantor_not_le_of_countable (Set.countable_singleton d)
    have hnot : ¬ ofCantor X ≤ d := hX d rfl
    ⟨d ⊔ ofCantor X, lt_iff_le_not_ge.2 ⟨le_sup_left, fun hle ↦ hnot (le_sup_right.trans hle)⟩⟩⟩

/-- Canonical bottom- and supremum-preserving homomorphism `WeakTruthTableDegree → TuringDegree`. -/
noncomputable def toTuringDegree : SupBotHom WeakTruthTableDegree TuringDegree where
  toFun := Quotient.lift TuringDegree.ofSet fun _ _ h ↦
    TuringDegree.ofSet_eq_ofSet_iff.2 (WeakTruthTableEquivalent.turingEquivalent_oracle h)
  map_sup' d₁ d₂ := Quotient.inductionOn₂' d₁ d₂ fun A B ↦ (TuringDegree.ofSet_sup_ofSet A B).symm
  map_bot' := TuringDegree.ofSet_empty

theorem toTuringDegree_def (d : WeakTruthTableDegree) : toTuringDegree d =
    Quotient.lift TuringDegree.ofSet (fun _ _ h ↦ TuringDegree.ofSet_eq_ofSet_iff.2
      (WeakTruthTableEquivalent.turingEquivalent_oracle h)) d := by rfl

@[simp, grind =] theorem toTuringDegree_ofSet (A : Set ℕ) :
    toTuringDegree (ofSet A) = TuringDegree.ofSet A := by rfl

@[simp, grind =] theorem toTuringDegree_ofCantor (X : ℕ → Bool) :
    toTuringDegree (ofCantor X) = TuringDegree.ofSet (cantorToSet X) := by rfl

/-- `WeakTruthTableDegree.toTuringDegree` is monotone. -/
theorem toTuringDegree_mono : Monotone toTuringDegree := OrderHomClass.mono toTuringDegree

@[simp, grind =] theorem toTuringDegree_eq_bot_iff {d : WeakTruthTableDegree} :
    toTuringDegree d = ⊥ ↔ d = ⊥ := WeakTruthTableDegree.ind (fun A ↦ by
  rw [toTuringDegree_ofSet, TuringDegree.ofSet_eq_bot_iff, ofSet_eq_bot_iff]) d

/-- Every Turing degree in the range of `WeakTruthTableDegree.toTuringDegree` is total. -/
theorem isTotal_toTuringDegree (d : WeakTruthTableDegree) : (toTuringDegree d).IsTotal :=
  WeakTruthTableDegree.ind (fun A ↦ TuringDegree.isTotal_ofSet A) d

/-- The range of `WeakTruthTableDegree.toTuringDegree` is the set of total Turing degrees. -/
theorem range_toTuringDegree : Set.range toTuringDegree = {d : TuringDegree | d.IsTotal} := by
  ext d; simp only [Set.mem_range, Set.mem_ofPred_eq]
  exact ⟨fun ⟨c, hc⟩ ↦ hc ▸ isTotal_toTuringDegree c,
    fun hd ↦ let ⟨A, hA⟩ := TuringDegree.isTotal_iff.1 hd; ⟨ofSet A, hA⟩⟩

end WeakTruthTableDegree

namespace TruthTableDegree

/-- Canonical surjective `SupBotHom` from `TruthTableDegree` onto `WeakTruthTableDegree`. -/
def toWeakTruthTableDegree : SupBotHom TruthTableDegree WeakTruthTableDegree where
  toFun := Quotient.lift WeakTruthTableDegree.ofSet fun _ _ h ↦
    WeakTruthTableDegree.ofSet_eq_ofSet_iff.2 (TruthTableEquivalent.weakTruthTableEquivalent h)
  map_sup' d₁ d₂ := Quotient.inductionOn₂' d₁ d₂ fun A B ↦
    (WeakTruthTableDegree.ofSet_sup_ofSet A B).symm
  map_bot' := by
    rw [TruthTableDegree.bot_def, TruthTableDegree.ofSet_def]
    exact WeakTruthTableDegree.ofSet_empty

theorem toWeakTruthTableDegree_def (d : TruthTableDegree) : toWeakTruthTableDegree d =
    Quotient.lift WeakTruthTableDegree.ofSet (fun _ _ h ↦ WeakTruthTableDegree.ofSet_eq_ofSet_iff.2
      (TruthTableEquivalent.weakTruthTableEquivalent h)) d := by rfl

@[simp, grind =] theorem toWeakTruthTableDegree_ofSet (A : Set ℕ) :
    toWeakTruthTableDegree (ofSet A) = WeakTruthTableDegree.ofSet A := by
  rw [toWeakTruthTableDegree_def, TruthTableDegree.ofSet_def]; rfl

@[simp, grind =] theorem toWeakTruthTableDegree_ofCantor (X : ℕ → Bool) :
    toWeakTruthTableDegree (ofCantor X) = WeakTruthTableDegree.ofCantor X := by
  rw [TruthTableDegree.ofCantor_def, toWeakTruthTableDegree_ofSet,
    WeakTruthTableDegree.ofCantor_def]

/-- `TruthTableDegree.toWeakTruthTableDegree` is surjective onto `WeakTruthTableDegree`. -/
theorem toWeakTruthTableDegree_surjective : Function.Surjective toWeakTruthTableDegree :=
  fun d ↦ WeakTruthTableDegree.ind (fun A ↦ ⟨ofSet A, toWeakTruthTableDegree_ofSet A⟩) d

/-- `TruthTableDegree.toWeakTruthTableDegree` is monotone. -/
theorem toWeakTruthTableDegree_mono : Monotone toWeakTruthTableDegree :=
  OrderHomClass.mono toWeakTruthTableDegree

@[simp, grind =] theorem toWeakTruthTableDegree_eq_bot_iff {d : TruthTableDegree} :
    toWeakTruthTableDegree d = ⊥ ↔ d = ⊥ := TruthTableDegree.ind (fun A ↦ by
  rw [toWeakTruthTableDegree_ofSet, WeakTruthTableDegree.ofSet_eq_bot_iff, ofSet_eq_bot_iff]) d

/-- Applying `WeakTruthTableDegree.toTuringDegree` to `toWeakTruthTableDegree` gives
`toTuringDegree`. -/
@[simp, grind =] theorem toTuringDegree_toWeakTruthTableDegree (d : TruthTableDegree) :
    WeakTruthTableDegree.toTuringDegree (toWeakTruthTableDegree d) = toTuringDegree d :=
  TruthTableDegree.ind (fun _ ↦ by simp) d

/-- Function-level factorization `toTuringDegree ∘ toWeakTruthTableDegree = toTuringDegree`. -/
theorem toTuringDegree_comp_toWeakTruthTableDegree :
    (WeakTruthTableDegree.toTuringDegree : WeakTruthTableDegree → TuringDegree) ∘
      toWeakTruthTableDegree = toTuringDegree := funext toTuringDegree_toWeakTruthTableDegree

/-- `SupBotHom` factorization `toTuringDegree.comp toWeakTruthTableDegree = toTuringDegree`. -/
theorem toTuringDegree_comp_toWeakTruthTableDegree_hom :
    WeakTruthTableDegree.toTuringDegree.comp toWeakTruthTableDegree = toTuringDegree :=
  DFunLike.ext _ _ toTuringDegree_toWeakTruthTableDegree

end TruthTableDegree

end PaperLib.Computability
