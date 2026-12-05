module

public import PaperLib.Logic.ReverseMathematics.ArithmeticalFormula
public import PaperLib.Logic.ReverseMathematics.TuringIdeal

import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases

/-!
# Oracle Evaluation Definability, $\mathsf{ACA}_0$ Turing Ideals, and $\mathsf{REC}$ Separation

This module establishes the computability-theoretic strength of arithmetical comprehension
$\mathsf{ACA}_0$ on $\omega$-models and separates $\mathsf{ACA}_0$ strictly from recursive
comprehension $\mathsf{RCA}_0$ ($\mathsf{REC}$):
- **Cantor section bridge for Turing ideals** (`IsTuringIdeal.cantorSection_mem`): connects
  `IsTuringIdeal.pair_section_mem` to `cantorSection`;
- **Arithmetical definability of single-oracle partial recursive evaluation**
  (`mem_eval_prec_iff_exists_list`, `mem_eval_prec_iff_exists_seqCode`, `mem_eval_rfind'_iff`,
  `oracleEvalFormula`, `holds_oracleEvalFormula_iff`, `oracleDomFormula`,
  `holds_oracleDomFormula_iff`): finite-sequence computation-trace characterization of primitive
  recursion and structural compilation of every program `c : TauCeti.Oracle.Single.Code` into a
  first-order arithmetical formula $\theta_c(t_x, t_y; Y)$ whose Tarskian satisfaction over `![B]`
  characterizes `ty.eval v ∈ Code.eval B.oracle c (tx.eval v)`;
- **Oracle halting domains, jumps, and Turing ideal structure of $\mathsf{ACA}_0$**
  (`IsACA0Model.dom_eval_mem`, `IsACA0Model.dom_mem_of_recursiveIn`,
  `IsACA0Model.dom_mem_of_partrec`, `IsACA0Model.jump_mem`, `IsACA0Model.pairedJump_mem`,
  `IsACA0Model.jump_empty_mem`, `IsACA0Model.mem_of_rePred`, `IsACA0Model.mem_of_turingReducible`,
  `IsACA0Model.isTuringIdeal`): every $\mathsf{ACA}_0$ $\omega$-model contains all relative halting
  sets, jumps, and c.e. sets, is downward closed under `≤ᵀ`, and is a Turing ideal;
- **Strict separation of $\mathsf{ACA}_0$ from $\mathsf{REC}$**
  (`computableOmegaModel_ssubset_of_isACA0Model`, `not_isACA0Model_computableOmegaModel`,
  `exists_isTuringIdeal_and_not_isACA0Model`, `sInter_isTuringIdeal_ssubset_sInter_isACA0Model`).

## Main declarations

- `IsTuringIdeal.cantorSection_mem`: closure of Turing ideals under `cantorSection`.
- `mem_eval_prec_iff_exists_list`, `mem_eval_prec_iff_exists_seqCode`, `mem_eval_rfind'_iff`:
  trace and minimization characterizations for `TauCeti.Oracle.Single.Code`.
- `oracleEvalFormula`, `holds_oracleEvalFormula_iff`, `oracleDomFormula`,
  `holds_oracleDomFormula_iff`, `comprehensionSet_oracleDomFormula`: syntactic arithmetical
  compilation of single-oracle partial recursive evaluation and halting domains.
- `IsACA0Model.dom_eval_mem`, `IsACA0Model.dom_mem_of_recursiveIn`, `IsACA0Model.jump_mem`,
  `IsACA0Model.pairedJump_mem`, `IsACA0Model.jump_empty_mem`, `IsACA0Model.mem_of_rePred`,
  `IsACA0Model.mem_of_turingReducible`, `IsACA0Model.isTuringIdeal`: halting-domain, jump, c.e., and
  Turing-ideal closure of $\mathsf{ACA}_0$ $\omega$-models.
- `computableOmegaModel_ssubset_of_isACA0Model`, `not_isACA0Model_computableOmegaModel`,
  `exists_isTuringIdeal_and_not_isACA0Model`,
  `sInter_isTuringIdeal_ssubset_sInter_isACA0Model`: strict separation of $\mathsf{REC}$ (Turing
  ideals / $\mathsf{RCA}_0$) from $\mathsf{ACA}_0$ $\omega$-models.
-/

@[expose] public section

open scoped Computability
open TauCeti.Oracle.Single

section CantorSectionBridge

/-- Every Turing ideal $\mathcal{M}$ is closed under Cantor pair sections
$\mathrm{cantorSection}\,A\,x = \{y \in \mathbb{N} \mid \langle x, y \rangle \in A\}$. -/
theorem IsTuringIdeal.cantorSection_mem {M : Set (Set ℕ)} (hM : IsTuringIdeal M) {A : Set ℕ}
    (hA : A ∈ M) (x : ℕ) : cantorSection A x ∈ M :=
  cantorSection_def A x ▸ hM.pair_section_mem hA x

end CantorSectionBridge

section OracleCodeDefinability

/-- **Primitive-recursion trace characterization (list form)**: for any partial oracle
$O : \mathbb{N} \to. \mathbb{N}$ and single-oracle codes $c_1, c_2$, evaluation of `Code.prec c₁ c₂`
at $x = \langle a, n \rangle$ halts with output $y$ if and only if there exists a computation trace
$\sigma \in \mathrm{List}\,\mathbb{N}$ of length $n + 1$ starting at an output of $c_1$ on $a$,
stepping via $c_2$, and ending at $\sigma_n = y$. -/
theorem mem_eval_prec_iff_exists_list {O : ℕ →. ℕ} {c₁ c₂ : Code} {x y : ℕ} :
    y ∈ Code.eval O (.prec c₁ c₂) x ↔
      ∃ σ : List ℕ,
        σ.length = x.unpair.2 + 1 ∧
        σ.getD 0 0 ∈ Code.eval O c₁ x.unpair.1 ∧
        (∀ k < x.unpair.2,
          σ.getD (k + 1) 0 ∈
            Code.eval O c₂ (Nat.pair x.unpair.1 (Nat.pair k (σ.getD k 0)))) ∧
        σ.getD x.unpair.2 0 = y := by
  conv_lhs => rw [← Nat.pair_unpair x]
  generalize x.unpair.1 = a, x.unpair.2 = n
  constructor
  · induction n generalizing y with
    | zero =>
      intro hy
      rw [Code.eval_prec_zero] at hy
      exact ⟨[y], rfl, by simpa using hy, fun _ hk ↦ absurd hk (Nat.not_lt_zero _), rfl⟩
    | succ n ih =>
      intro hy
      rw [Code.eval_prec_succ] at hy
      obtain ⟨z, hz, hy⟩ := Part.mem_bind_iff.1 hy
      obtain ⟨σ, hlen, h0, hstep, hn⟩ := ih hz
      refine ⟨σ ++ [y], by simp [hlen], ?_, ?_, by simp [← hlen]⟩
      · rw [List.getD_append σ [y] 0 0 (by omega)]
        exact h0
      · intro k hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | hkeq
        · rw [List.getD_append σ [y] 0 (k + 1) (by omega), List.getD_append σ [y] 0 k (by omega)]
          exact hstep k hlt
        · subst hkeq
          rw [List.getD_append σ [y] 0 k (by omega), hn, ← hlen]
          simpa using hy
  · rintro ⟨σ, _, h0, hstep, rfl⟩
    suffices ∀ j ≤ n, σ.getD j 0 ∈ Code.eval O (.prec c₁ c₂) (Nat.pair a j) from
      this n le_rfl
    intro j hj
    induction j with
    | zero => simpa [Code.eval_prec_zero] using h0
    | succ j ih =>
      have hlt : j < n := Nat.lt_of_succ_le hj
      rw [Code.eval_prec_succ]
      exact Part.mem_bind_iff.2 ⟨σ.getD j 0, ih (Nat.le_of_lt hlt), hstep j hlt⟩

/-- **Primitive-recursion trace characterization (sequence-code form)**: evaluation of
`Code.prec c₁ c₂` relative to $O$ at $x$ halts with output $y$ iff there exists a Cantor sequence
code $s \in \mathbb{N}$ of decoded length $\pi_2(x) + 1$ recording stage outputs via `seqGet`. -/
theorem mem_eval_prec_iff_exists_seqCode {O : ℕ →. ℕ} {c₁ c₂ : Code} {x y : ℕ} :
    y ∈ Code.eval O (.prec c₁ c₂) x ↔
      ∃ s : ℕ,
        seqLength s = x.unpair.2 + 1 ∧
        seqGet s 0 ∈ Code.eval O c₁ x.unpair.1 ∧
        (∀ k < x.unpair.2,
          seqGet s (k + 1) ∈
            Code.eval O c₂ (Nat.pair x.unpair.1 (Nat.pair k (seqGet s k)))) ∧
        seqGet s x.unpair.2 = y := by
  rw [mem_eval_prec_iff_exists_list]
  refine ⟨fun ⟨σ, h1, h2, h3, h4⟩ ↦ ⟨encodeSeq σ, by simpa using h1, by simpa using h2,
      fun k hk ↦ by simpa using h3 k hk, by simpa using h4⟩,
    fun ⟨s, h1, h2, h3, h4⟩ ↦ ⟨decodeSeq s, ?_, ?_, ?_, ?_⟩⟩
  · rw [← seqLength_encodeSeq, encodeSeq_decodeSeq]; exact h1
  · rw [← seqGet_encodeSeq, encodeSeq_decodeSeq]; exact h2
  · intro k hk
    rw [← seqGet_encodeSeq, ← seqGet_encodeSeq, encodeSeq_decodeSeq]
    exact h3 k hk
  · rw [← seqGet_encodeSeq, encodeSeq_decodeSeq]; exact h4

/-- **Shifted unbounded-minimization characterization**: `Code.rfind' c₁` on $x = \langle a, m_0
\rangle$ relative to $O$ halts with output $y$ iff $y = d + m_0$ for some $d \in \mathbb{N}$ such
that $c_1$ outputs $0$ at $\langle a, d + m_0 \rangle$ and outputs a nonzero value at
$\langle a, i + m_0 \rangle$ for every $i < d$. -/
theorem mem_eval_rfind'_iff {O : ℕ →. ℕ} {c₁ : Code} {x y : ℕ} :
    y ∈ Code.eval O (.rfind' c₁) x ↔
      ∃ d : ℕ,
        d + x.unpair.2 = y ∧
        0 ∈ Code.eval O c₁ (Nat.pair x.unpair.1 (d + x.unpair.2)) ∧
        ∀ i < d, ∃ w : ℕ, w ≠ 0 ∧
          w ∈ Code.eval O c₁ (Nat.pair x.unpair.1 (i + x.unpair.2)) := by
  conv_lhs => rw [← Nat.pair_unpair x]
  rw [Code.eval_rfind', Part.mem_map_iff]
  refine exists_congr fun d ↦ ?_
  rw [and_comm]
  refine and_congr_right fun _ ↦ Nat.mem_rfind.trans (and_congr ?_
    (forall_congr' fun i ↦ imp_congr_right fun _ ↦ ?_))
  · exact (Part.mem_map_iff _).trans
      ⟨fun ⟨w, hw, h0⟩ ↦ of_decide_eq_true h0 ▸ hw, fun h0 ↦ ⟨0, h0, rfl⟩⟩
  · exact (Part.mem_map_iff _).trans
      ⟨fun ⟨w, hw, h0⟩ ↦ ⟨w, of_decide_eq_false h0, hw⟩,
        fun ⟨w, hne, hw⟩ ↦ ⟨w, hw, decide_eq_false hne⟩⟩

/-- Compiles a single-oracle partial recursive code `c : TauCeti.Oracle.Single.Code` and terms
`tx ty : ArithTerm m` into a first-order arithmetical formula $\theta_c(t_x, t_y; Y_0)$ in $m$ free
number variables and $1$ set parameter such that $\mathbb{N} \vDash \theta_c[v, B]$ holds iff
`ty.eval v ∈ Code.eval B.oracle c (tx.eval v)`. -/
def oracleEvalFormula : ∀ {m : ℕ}, Code → ArithTerm m → ArithTerm m → ArithFormula m 1
  | _, .zero, _, ty => .eq ty (.const 0)
  | _, .succ, tx, ty => .eq ty (.succ tx)
  | _, .left, tx, ty => .eq ty (.unpair1 tx)
  | _, .right, tx, ty => .eq ty (.unpair2 tx)
  | _, .oracle, tx, ty =>
      .or (.and (.mem 0 tx) (.eq ty (.const 1)))
          (.and (.not (.mem 0 tx)) (.eq ty (.const 0)))
  | _, .pair c₁ c₂, tx, ty =>
      .ex (.ex (.and (oracleEvalFormula c₁ tx.lift.lift (.var (Fin.succ 0)))
        (.and (oracleEvalFormula c₂ tx.lift.lift (.var 0))
          (.eq ty.lift.lift (.pair (.var (Fin.succ 0)) (.var 0))))))
  | _, .comp c₁ c₂, tx, ty =>
      .ex (.and (oracleEvalFormula c₂ tx.lift (.var 0))
        (oracleEvalFormula c₁ (.var 0) ty.lift))
  | _, .prec c₁ c₂, tx, ty =>
      .ex (.and (.eq (.seqLength (.var 0)) (.succ (.unpair2 tx.lift)))
        (.and (oracleEvalFormula c₁ (.unpair1 tx.lift) (.seqGet (.var 0) (.const 0)))
          (.and (.ball (.unpair2 tx.lift)
              (oracleEvalFormula c₂
                (.pair (.unpair1 tx.lift.lift)
                  (.pair (.var 0) (.seqGet (.var (Fin.succ 0)) (.var 0))))
                (.seqGet (.var (Fin.succ 0)) (.succ (.var 0)))))
            (.eq (.seqGet (.var 0) (.unpair2 tx.lift)) ty.lift))))
  | _, .rfind' c₁, tx, ty =>
      .ex (.and (.eq (.add (.var 0) (.unpair2 tx.lift)) ty.lift)
        (.and (oracleEvalFormula c₁
            (.pair (.unpair1 tx.lift) (.add (.var 0) (.unpair2 tx.lift))) (.const 0))
          (.ball (.var 0) (.ex (.and (.ne (.var 0) (.const 0))
            (oracleEvalFormula c₁
              (.pair (.unpair1 tx.lift.lift.lift)
                (.add (.var (Fin.succ 0)) (.unpair2 tx.lift.lift.lift)))
              (.var 0)))))))

section OracleEvalFormulaSimp

variable {m : ℕ} (tx ty : ArithTerm m)

/-- Unfolding of `oracleEvalFormula` on `Code.zero`. -/
@[simp] theorem oracleEvalFormula_zero : oracleEvalFormula .zero tx ty = .eq ty (.const 0) := rfl

/-- Unfolding of `oracleEvalFormula` on `Code.succ`. -/
@[simp] theorem oracleEvalFormula_succ : oracleEvalFormula .succ tx ty = .eq ty (.succ tx) := rfl

/-- Unfolding of `oracleEvalFormula` on `Code.left`. -/
@[simp] theorem oracleEvalFormula_left :
    oracleEvalFormula .left tx ty = .eq ty (.unpair1 tx) := rfl

/-- Unfolding of `oracleEvalFormula` on `Code.right`. -/
@[simp] theorem oracleEvalFormula_right :
    oracleEvalFormula .right tx ty = .eq ty (.unpair2 tx) := rfl

/-- Unfolding of `oracleEvalFormula` on `Code.oracle`. -/
@[simp] theorem oracleEvalFormula_oracle :
    oracleEvalFormula .oracle tx ty =
      .or (.and (.mem 0 tx) (.eq ty (.const 1)))
          (.and (.not (.mem 0 tx)) (.eq ty (.const 0))) := rfl

/-- Unfolding of `oracleEvalFormula` on `Code.pair c₁ c₂`. -/
@[simp] theorem oracleEvalFormula_pair (c₁ c₂ : Code) :
    oracleEvalFormula (.pair c₁ c₂) tx ty =
      .ex (.ex (.and (oracleEvalFormula c₁ tx.lift.lift (.var (Fin.succ 0)))
        (.and (oracleEvalFormula c₂ tx.lift.lift (.var 0))
          (.eq ty.lift.lift (.pair (.var (Fin.succ 0)) (.var 0)))))) := rfl

/-- Unfolding of `oracleEvalFormula` on `Code.comp c₁ c₂`. -/
@[simp] theorem oracleEvalFormula_comp (c₁ c₂ : Code) :
    oracleEvalFormula (.comp c₁ c₂) tx ty =
      .ex (.and (oracleEvalFormula c₂ tx.lift (.var 0))
        (oracleEvalFormula c₁ (.var 0) ty.lift)) := rfl

/-- Unfolding of `oracleEvalFormula` on `Code.prec c₁ c₂`. -/
@[simp] theorem oracleEvalFormula_prec (c₁ c₂ : Code) :
    oracleEvalFormula (.prec c₁ c₂) tx ty =
      .ex (.and (.eq (.seqLength (.var 0)) (.succ (.unpair2 tx.lift)))
        (.and (oracleEvalFormula c₁ (.unpair1 tx.lift) (.seqGet (.var 0) (.const 0)))
          (.and (.ball (.unpair2 tx.lift)
              (oracleEvalFormula c₂
                (.pair (.unpair1 tx.lift.lift)
                  (.pair (.var 0) (.seqGet (.var (Fin.succ 0)) (.var 0))))
                (.seqGet (.var (Fin.succ 0)) (.succ (.var 0)))))
            (.eq (.seqGet (.var 0) (.unpair2 tx.lift)) ty.lift)))) := rfl

/-- Unfolding of `oracleEvalFormula` on `Code.rfind' c₁`. -/
@[simp] theorem oracleEvalFormula_rfind' (c₁ : Code) :
    oracleEvalFormula (.rfind' c₁) tx ty =
      .ex (.and (.eq (.add (.var 0) (.unpair2 tx.lift)) ty.lift)
        (.and (oracleEvalFormula c₁
            (.pair (.unpair1 tx.lift) (.add (.var 0) (.unpair2 tx.lift))) (.const 0))
          (.ball (.var 0) (.ex (.and (.ne (.var 0) (.const 0))
            (oracleEvalFormula c₁
              (.pair (.unpair1 tx.lift.lift.lift)
                (.add (.var (Fin.succ 0)) (.unpair2 tx.lift.lift.lift)))
              (.var 0))))))) := rfl

end OracleEvalFormulaSimp

/-- **Arithmetical definability of single-oracle partial recursive evaluation**: for every code `c`,
terms `tx ty : ArithTerm m`, assignment `v : Fin m → ℕ`, and oracle `B : Set ℕ`,
`(oracleEvalFormula c tx ty).Holds v ![B]` holds iff `Code.eval B.oracle c (tx.eval v)` halts with
output `ty.eval v`. -/
@[simp, grind =] theorem holds_oracleEvalFormula_iff {m : ℕ} (c : Code) (tx ty : ArithTerm m)
    (v : Fin m → ℕ) (B : Set ℕ) :
    (oracleEvalFormula c tx ty).Holds v ![B] ↔
      ty.eval v ∈ Code.eval B.oracle c (tx.eval v) := by
  induction c generalizing m with
  | zero | succ | left | right => simp
  | oracle =>
    simp only [oracleEvalFormula_oracle, ArithFormula.holds_or, ArithFormula.holds_and,
      ArithFormula.holds_mem, ArithFormula.holds_eq, ArithFormula.holds_not,
      ArithTerm.eval_const, Matrix.cons_val_zero, Code.eval_oracle, Set.oracle_apply,
      Part.mem_some_iff]
    by_cases hx : tx.eval v ∈ B <;> simp [hx]
  | pair c₁ c₂ ih₁ ih₂ =>
    rw [Code.mem_eval_pair]
    simp only [oracleEvalFormula_pair, ArithFormula.holds_ex, ArithFormula.holds_and,
      ArithFormula.holds_eq, ih₁, ih₂, ArithTerm.eval_lift, ArithTerm.eval_var,
      ArithTerm.eval_pair, Fin.cons_zero, Fin.cons_succ]
    exact ⟨fun ⟨y₁, y₂, h₁, h₂, hy⟩ ↦ ⟨y₁, h₁, y₂, h₂, hy.symm⟩,
      fun ⟨y₁, h₁, y₂, h₂, hy⟩ ↦ ⟨y₁, y₂, h₁, h₂, hy.symm⟩⟩
  | comp c₁ c₂ ih₁ ih₂ =>
    simp only [oracleEvalFormula_comp, ArithFormula.holds_ex, ArithFormula.holds_and, ih₁, ih₂,
      ArithTerm.eval_lift, ArithTerm.eval_var, Fin.cons_zero, Code.eval_comp]
    exact Part.mem_bind_iff.symm
  | prec c₁ c₂ ih₁ ih₂ =>
    rw [mem_eval_prec_iff_exists_seqCode]
    simp [ih₁, ih₂]
  | rfind' c₁ ih₁ =>
    rw [mem_eval_rfind'_iff]
    simp [ih₁]

/-- Unary arithmetical formula in one set parameter defining the halting domain
$\{x \in \mathbb{N} \mid \Phi^{Y_0}_c(x)\downarrow\}$ of single-oracle code `c`. -/
def oracleDomFormula (c : Code) : ArithFormula 1 1 :=
  .ex (oracleEvalFormula c (.var (Fin.succ 0)) (.var 0))

/-- Definitional unfolding of `oracleDomFormula`. -/
theorem oracleDomFormula_def (c : Code) :
    oracleDomFormula c = .ex (oracleEvalFormula c (.var (Fin.succ 0)) (.var 0)) := rfl

/-- Satisfaction of `oracleDomFormula c` at `![x]` and `![B]` characterizes halting of `c` on input
`x` relative to `B.oracle`. -/
@[simp, grind =] theorem holds_oracleDomFormula_iff (c : Code) (x : ℕ) (B : Set ℕ) :
    (oracleDomFormula c).Holds ![x] ![B] ↔ (Code.eval B.oracle c x).Dom := by
  simp [oracleDomFormula_def, Part.dom_iff_mem]

/-- The comprehension set of `oracleDomFormula c` at `![B]` is the halting domain of `c` relative
to `B.oracle`. -/
@[simp] theorem comprehensionSet_oracleDomFormula (c : Code) (B : Set ℕ) :
    (oracleDomFormula c).comprehensionSet ![B] = {x : ℕ | (Code.eval B.oracle c x).Dom} := by
  ext x; simp

end OracleCodeDefinability

section ACA0TuringIdealAndSeparation

namespace IsACA0Model

variable {M : Set (Set ℕ)} (hM : IsACA0Model M)
include hM

/-- Every $\mathsf{ACA}_0$ $\omega$-model contains the halting domain
$\{x \in \mathbb{N} \mid \Phi^B_c(x)\downarrow\}$ for every $B \in \mathcal{M}$ and single-oracle
code `c`. -/
theorem dom_eval_mem {B : Set ℕ} (hB : B ∈ M) (c : Code) :
    {x : ℕ | (Code.eval B.oracle c x).Dom} ∈ M :=
  comprehensionSet_oracleDomFormula c B ▸
    hM.comprehensionSet_mem (oracleDomFormula c) (fun i ↦ by fin_cases i; exact hB)

/-- Every $\mathsf{ACA}_0$ $\omega$-model contains the domain of every partial function recursive in
`B.oracle` for $B \in \mathcal{M}$. -/
theorem dom_mem_of_recursiveIn {B : Set ℕ} (hB : B ∈ M) {f : ℕ →. ℕ}
    (hf : Nat.RecursiveIn {B.oracle} f) : {x : ℕ | (f x).Dom} ∈ M := by
  obtain ⟨c, rfl⟩ := Code.exists_code.1 hf
  exact hM.dom_eval_mem hB c

/-- Every $\mathsf{ACA}_0$ $\omega$-model contains the halting domain of every partial recursive
function `f : ℕ →. ℕ`. -/
theorem dom_mem_of_partrec {f : ℕ →. ℕ} (hf : Nat.Partrec f) : {x : ℕ | (f x).Dom} ∈ M :=
  hM.dom_mem_of_recursiveIn hM.empty_mem hf.recursiveIn

/-- Every $\mathsf{ACA}_0$ $\omega$-model is closed under the Turing jump $B \mapsto B'$. -/
theorem jump_mem {B : Set ℕ} (hB : B ∈ M) : B.jump ∈ M := by
  have hdom : {e : ℕ | (Code.eval B.oracle (Denumerable.ofNat Code e) e).Dom} = B.jump := by
    ext e; simp
  exact hdom ▸ hM.dom_mem_of_recursiveIn hB B.recursiveIn_eval_diag

/-- Every $\mathsf{ACA}_0$ $\omega$-model contains the diagonal halting set $K = \emptyset'$. -/
theorem jump_empty_mem : (∅ : Set ℕ).jump ∈ M :=
  hM.jump_mem hM.empty_mem

/-- Every $\mathsf{ACA}_0$ $\omega$-model is downward closed under Turing reducibility `≤ᵀ`. -/
theorem mem_of_turingReducible {A B : Set ℕ} (hB : B ∈ M) (hAB : A.oracle ≤ᵀ B.oracle) : A ∈ M := by
  obtain ⟨c, hc⟩ := Code.turingReducible_iff_exists_code.1 hAB
  refine hM.mem_of_arith1 hB (oracleEvalFormula c (.var 0) (.const 1)) fun n ↦ ?_
  rw [holds_oracleEvalFormula_iff, ArithTerm.eval_const, ArithTerm.eval_var, Matrix.cons_val_zero,
    hc, Set.oracle_apply, Part.mem_some_iff]
  by_cases hn : n ∈ A <;> simp [hn]

/-- **Every $\mathsf{ACA}_0$ $\omega$-model is a Turing ideal**. -/
theorem isTuringIdeal : IsTuringIdeal M :=
  ⟨hM.nonempty, fun _ _ hB hAB ↦ hM.mem_of_turingReducible hB hAB,
    fun _ _ hA hB ↦ hM.turingJoin_mem hA hB⟩

/-- Every $\mathsf{ACA}_0$ $\omega$-model is closed under the paired halting jump
`Set.pairedJump`. -/
theorem pairedJump_mem {B : Set ℕ} (hB : B ∈ M) : B.pairedJump ∈ M :=
  hM.isTuringIdeal.mem_of_turingEquivalent (hM.jump_mem hB)
    (Set.turingEquivalent_jump_pairedJump B).symm

/-- Every $\mathsf{ACA}_0$ $\omega$-model contains the unrelativized paired halting set
$K_0 = \emptyset.\mathrm{pairedJump}$. -/
theorem pairedJump_empty_mem : (∅ : Set ℕ).pairedJump ∈ M :=
  hM.pairedJump_mem hM.empty_mem

/-- Every recursively enumerable subset $S \subseteq \mathbb{N}$ belongs to every $\mathsf{ACA}_0$
$\omega$-model. -/
theorem mem_of_rePred {S : Set ℕ} (hS : REPred (· ∈ S)) : S ∈ M :=
  hM.mem_of_turingReducible hM.jump_empty_mem (Set.turingReducible_jump_of_rePred ∅ hS)

end IsACA0Model

/-- The computable $\omega$-model $\mathsf{REC}$ is strictly contained in every $\mathsf{ACA}_0$
$\omega$-model $\mathcal{M}$ ($K = \emptyset' \in \mathcal{M} \setminus \mathsf{REC}$). -/
theorem computableOmegaModel_ssubset_of_isACA0Model {M : Set (Set ℕ)} (hM : IsACA0Model M) :
    computableOmegaModel ⊂ M :=
  Set.ssubset_iff_subset_ne.2 ⟨computableOmegaModel_subset hM.isTuringIdeal,
    fun h ↦ jump_empty_notMem_computableOmegaModel (h ▸ hM.jump_empty_mem)⟩

/-- **Strict separation of $\mathsf{ACA}_0$ from $\mathsf{RCA}_0$ ($\mathsf{REC}$)**: the minimum
Turing ideal `computableOmegaModel` does not satisfy $\mathsf{ACA}_0$. -/
theorem not_isACA0Model_computableOmegaModel : ¬ IsACA0Model computableOmegaModel :=
  fun hM ↦ jump_empty_notMem_computableOmegaModel hM.jump_empty_mem

/-- There exists a Turing ideal ($\omega$-model of $\mathsf{RCA}_0$) that does not satisfy
$\mathsf{ACA}_0$, witnessed by $\mathsf{REC}$. -/
theorem exists_isTuringIdeal_and_not_isACA0Model :
    ∃ M : Set (Set ℕ), IsTuringIdeal M ∧ ¬ IsACA0Model M :=
  ⟨computableOmegaModel, isTuringIdeal_computableOmegaModel, not_isACA0Model_computableOmegaModel⟩

/-- The minimum Turing ideal $\bigcap \{\mathcal{M} \mid \mathrm{IsTuringIdeal}\,\mathcal{M}\}$ is
strictly contained in the minimum $\mathsf{ACA}_0$ $\omega$-model
$\bigcap \{\mathcal{M} \mid \mathrm{IsACA0Model}\,\mathcal{M}\}$. -/
theorem sInter_isTuringIdeal_ssubset_sInter_isACA0Model :
    ⋂₀ {M : Set (Set ℕ) | IsTuringIdeal M} ⊂ ⋂₀ {M : Set (Set ℕ) | IsACA0Model M} := by
  rw [sInter_isTuringIdeal_eq_computableOmegaModel]
  exact computableOmegaModel_ssubset_of_isACA0Model (isACA0Model_sInter fun _ hM ↦ hM)

end ACA0TuringIdealAndSeparation
