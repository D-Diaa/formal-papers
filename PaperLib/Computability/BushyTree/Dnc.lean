module

public import PaperLib.Computability.BushyTree.Basic
public import PaperLib.Computability.BushyTree.OraclePrefix

import TauCeti.Computability.SingleOracle.Relative

-- Proof-only: expose `Code.encodeCode` on constructors to establish `Code.ofNatCode 0 = Code.zero`.
import all TauCeti.Computability.SingleOracle.Code

/-!
# Diagonally Non-Computable Functions and 2-Smallness

This module develops relativized diagonally non-computable ($\mathrm{DNC}^X$) functions and their
associated diagonal collision set $B_{\mathrm{DNC}}^X \subseteq \omega^{<\omega}$, linking the
prefix-tree combinatorics of `PaperLib.Computability.BushyTree.Basic` with the finite-prefix
oracle evaluation of `PaperLib.Computability.BushyTree.OraclePrefix`.

After bridging `IsSeqPrefix` with `evalOnJoinSeqPrefix` and `evalOnSeqPrefix`, we isolate the
zero-index obstruction under the explicit Gödel numbering of `TauCeti.Oracle.Single.Code`
(`Code.ofNatCode 0 = Code.zero`, forcing $f(0) \ge 1$ for every $f \in \mathrm{DNC}^X$ and
ruling out $h$-bounded $\mathrm{DNC}^X$ functions when $h(0) \le 1$). We then prove
diagonalization against `{X.oracle}`-computable functions, existence of $h$-bounded
$\mathrm{DNC}^X$ functions whenever $h(n) \ge 2$ everywhere (and pointwise `≤ h` when $h(n) \ge 1$),
the c.e.-in-$X$ complexity of `dncBadStrings X`, and the fundamental $2$-smallness theorem
showing `IsBigAbove 2 σ (dncBadStrings X) ↔ σ ∈ dncBadStrings X` (equivalently, `dncBadStrings X`
is $2$-small above every string outside it and $2$-bushy-closed), together with the sharpness
witness showing $1$-bigness above `[]`.

## Main declarations

- Prefix-oracle bridges: `mem_eval_turingJoin_cantorGraph_of_isSeqPrefix`,
  `mem_eval_turingJoin_cantorGraph_iff_exists_isSeqPrefix`,
  `mem_eval_turingJoin_cantorGraph_iff_exists_seqPrefix`,
  `dom_eval_turingJoin_cantorGraph_iff_exists_isSeqPrefix`,
  `mem_eval_cantorGraph_of_isSeqPrefix`, `mem_eval_cantorGraph_iff_exists_isSeqPrefix`,
  `mem_eval_cantorGraph_iff_exists_seqPrefix`, `dom_eval_cantorGraph_iff_exists_isSeqPrefix`.
- Zero-index evaluation: `ofNatCode_zero_eq`, `eval_ofNatCode_zero`,
  `mem_eval_ofNatCode_zero_iff`, `zero_mem_eval_ofNatCode_zero_oracle`,
  `zero_mem_eval_ofNatCode_zero`.
- Relativized $\mathrm{DNC}^X$ functions: `IsDNCRelativeTo`, `isDNCRelativeTo_def`,
  `isDNCRelativeTo_iff`, `isDNCRelativeTo_iff_forall_code`, `IsDNCRelativeTo.ne_of_mem_eval`,
  `isDNCRelativeTo_iff_forall_ne`, `IsDNCRelativeTo.apply_zero_ne_zero`,
  `IsDNCRelativeTo.one_le_apply_zero`, `not_isDNCRelativeTo_of_apply_zero_eq_zero`,
  `IsDNCRelativeTo.apply_zero_eq_one_of_lt_two`, `not_isDNCRelativeTo_of_mem_boundedSeqs_of_le_one`,
  `boundedSeqs_inter_isDNCRelativeTo_eq_empty_of_le_one`, `not_computableIn_of_isDNCRelativeTo`,
  `not_computable_of_isDNCRelativeTo`, `exists_mem_boundedSeqs_and_isDNCRelativeTo`,
  `exists_isLeBounded_and_isDNCRelativeTo`, `exists_isDNCRelativeTo`.
- Bad strings & $2$-smallness: `dncBadStrings`, `dncBadStrings_def`, `mem_dncBadStrings_iff`,
  `nil_notMem_dncBadStrings`, `dncBadStrings_of_isPrefix`,
  `append_singleton_mem_dncBadStrings_iff`, `isDNCRelativeTo_iff_forall_isSeqPrefix_notMem`,
  `isDNCRelativeTo_iff_forall_seqPrefix_notMem`, `rePredIn_mem_dncBadStrings`,
  `isSigma_one_mem_dncBadStrings`, `mem_dncBadStrings_of_isBigAbove_two`,
  `isBigAbove_two_dncBadStrings_iff`, `isSmallAbove_two_dncBadStrings_iff`,
  `isSmallAbove_two_dncBadStrings_of_notMem`, `isSmallAbove_two_nil_dncBadStrings`,
  `exists_append_lt_notMem_dncBadStrings`.
- Witnesses & sharpness: `singleton_mem_dncBadStrings_iff`, `singleton_zero_mem_dncBadStrings`,
  `singleton_one_notMem_dncBadStrings`, `isBigAbove_one_nil_dncBadStrings`,
  `not_isSmallAbove_one_nil_dncBadStrings`, `not_isDNCRelativeTo_const_zero`,
  `exists_not_isDNCRelativeTo`, `exists_mem_dncBadStrings`, `exists_notMem_dncBadStrings`.
-/

public section

open TauCeti.Oracle.Single PaperLib.Computability

namespace Computability

/-! ### Bridges between `IsSeqPrefix` and finite-prefix oracle evaluation -/

section SeqPrefixBridge

/-- Soundness of `evalOnJoinSeqPrefix` stated directly in terms of `IsSeqPrefix`. -/
theorem mem_eval_turingJoin_cantorGraph_of_isSeqPrefix {X : Set ℕ} {τ : List ℕ} {f : ℕ → ℕ}
    (hτ : IsSeqPrefix τ f) {e x y : ℕ} (h : evalOnJoinSeqPrefix X τ e x = some y) :
    y ∈ Code.eval (X.turingJoin (cantorGraph f)).oracle (Code.ofNatCode e) x :=
  mem_eval_turingJoin_cantorGraph_of_evalOnJoinSeqPrefix (isSeqPrefix_iff.mp hτ) h

/-- Soundness and completeness of `evalOnJoinSeqPrefix` phrased via `seqPrefix f n`. -/
theorem mem_eval_turingJoin_cantorGraph_iff_exists_seqPrefix {X : Set ℕ} {f : ℕ → ℕ}
    {e x y : ℕ} :
    y ∈ Code.eval (X.turingJoin (cantorGraph f)).oracle (Code.ofNatCode e) x ↔
      ∃ n : ℕ, evalOnJoinSeqPrefix X (seqPrefix f n) e x = some y := by
  simpa [seqPrefix_def] using
    (mem_eval_turingJoin_cantorGraph_iff_exists_evalOnJoinSeqPrefix (X := X) (f := f)
      (e := e) (x := x) (y := y))

/-- Soundness and completeness of `evalOnJoinSeqPrefix` phrased via `IsSeqPrefix`. -/
theorem mem_eval_turingJoin_cantorGraph_iff_exists_isSeqPrefix {X : Set ℕ} {f : ℕ → ℕ}
    {e x y : ℕ} :
    y ∈ Code.eval (X.turingJoin (cantorGraph f)).oracle (Code.ofNatCode e) x ↔
      ∃ τ : List ℕ, IsSeqPrefix τ f ∧ evalOnJoinSeqPrefix X τ e x = some y := by
  rw [mem_eval_turingJoin_cantorGraph_iff_exists_seqPrefix]
  exact ⟨fun ⟨n, hn⟩ ↦ ⟨seqPrefix f n, isSeqPrefix_seqPrefix f n, hn⟩,
    fun ⟨τ, hτ, hy⟩ ↦ ⟨τ.length, (isSeqPrefix_iff_eq_seqPrefix.mp hτ) ▸ hy⟩⟩

/-- Halting domain characterization for `evalOnJoinSeqPrefix` phrased via `IsSeqPrefix`. -/
theorem dom_eval_turingJoin_cantorGraph_iff_exists_isSeqPrefix {X : Set ℕ} {f : ℕ → ℕ}
    {e x : ℕ} :
    (Code.eval (X.turingJoin (cantorGraph f)).oracle (Code.ofNatCode e) x).Dom ↔
      ∃ τ : List ℕ, IsSeqPrefix τ f ∧ (evalOnJoinSeqPrefix X τ e x).isSome := by
  rw [Part.dom_iff_mem]
  simp only [mem_eval_turingJoin_cantorGraph_iff_exists_isSeqPrefix, Option.isSome_iff_exists]
  exact ⟨fun ⟨y, τ, hτ, hy⟩ ↦ ⟨τ, hτ, y, hy⟩, fun ⟨τ, hτ, y, hy⟩ ↦ ⟨y, τ, hτ, hy⟩⟩

/-- Soundness of `evalOnSeqPrefix` stated directly in terms of `IsSeqPrefix`. -/
theorem mem_eval_cantorGraph_of_isSeqPrefix {τ : List ℕ} {f : ℕ → ℕ}
    (hτ : IsSeqPrefix τ f) {e x y : ℕ} (h : evalOnSeqPrefix τ e x = some y) :
    y ∈ Code.eval (cantorGraph f).oracle (Code.ofNatCode e) x :=
  mem_eval_cantorGraph_of_evalOnSeqPrefix (isSeqPrefix_iff.mp hτ) h

/-- Soundness and completeness of `evalOnSeqPrefix` phrased via `seqPrefix f n`. -/
theorem mem_eval_cantorGraph_iff_exists_seqPrefix {f : ℕ → ℕ} {e x y : ℕ} :
    y ∈ Code.eval (cantorGraph f).oracle (Code.ofNatCode e) x ↔
      ∃ n : ℕ, evalOnSeqPrefix (seqPrefix f n) e x = some y := by
  simpa [seqPrefix_def] using
    (mem_eval_cantorGraph_iff_exists_evalOnSeqPrefix (f := f) (e := e) (x := x) (y := y))

/-- Soundness and completeness of `evalOnSeqPrefix` phrased via `IsSeqPrefix`. -/
theorem mem_eval_cantorGraph_iff_exists_isSeqPrefix {f : ℕ → ℕ} {e x y : ℕ} :
    y ∈ Code.eval (cantorGraph f).oracle (Code.ofNatCode e) x ↔
      ∃ τ : List ℕ, IsSeqPrefix τ f ∧ evalOnSeqPrefix τ e x = some y := by
  rw [mem_eval_cantorGraph_iff_exists_seqPrefix]
  exact ⟨fun ⟨n, hn⟩ ↦ ⟨seqPrefix f n, isSeqPrefix_seqPrefix f n, hn⟩,
    fun ⟨τ, hτ, hy⟩ ↦ ⟨τ.length, (isSeqPrefix_iff_eq_seqPrefix.mp hτ) ▸ hy⟩⟩

/-- Halting domain characterization for `evalOnSeqPrefix` phrased via `IsSeqPrefix`. -/
theorem dom_eval_cantorGraph_iff_exists_isSeqPrefix {f : ℕ → ℕ} {e x : ℕ} :
    (Code.eval (cantorGraph f).oracle (Code.ofNatCode e) x).Dom ↔
      ∃ τ : List ℕ, IsSeqPrefix τ f ∧ (evalOnSeqPrefix τ e x).isSome := by
  rw [Part.dom_iff_mem]
  simp only [mem_eval_cantorGraph_iff_exists_isSeqPrefix, Option.isSome_iff_exists]
  exact ⟨fun ⟨y, τ, hτ, hy⟩ ↦ ⟨τ, hτ, y, hy⟩, fun ⟨τ, hτ, y, hy⟩ ↦ ⟨y, τ, hτ, hy⟩⟩

end SeqPrefixBridge

/-! ### Zero-index program evaluation -/

section ZeroIndex

private theorem encodeCode_zero_eq : Code.encodeCode Code.zero = 0 := by rfl

/-- Under the explicit Gödel numbering of `TauCeti.Oracle.Single.Code`, index `0` decodes to the
constant-zero instruction `Code.zero`. -/
theorem ofNatCode_zero_eq : Code.ofNatCode 0 = Code.zero := by
  rw [← encodeCode_zero_eq, Code.ofNatCode_encodeCode]

/-- Relative to any partial oracle `O : ℕ →. ℕ`, program `0` returns `Part.some 0` on every
input `x`. -/
theorem eval_ofNatCode_zero (O : ℕ →. ℕ) (x : ℕ) :
    Code.eval O (Code.ofNatCode 0) x = Part.some 0 := by
  rw [ofNatCode_zero_eq, Code.eval_zero]

/-- Membership characterization for program `0`: relative to any partial oracle `O`, the unique
output of `Code.ofNatCode 0` on input `x` is `0`. -/
theorem mem_eval_ofNatCode_zero_iff (O : ℕ →. ℕ) (x y : ℕ) :
    y ∈ Code.eval O (Code.ofNatCode 0) x ↔ y = 0 := by
  rw [eval_ofNatCode_zero, Part.mem_some_iff, eq_comm]

/-- For every partial oracle `O : ℕ →. ℕ` and input `x`, `0` is an output of program `0`. -/
theorem zero_mem_eval_ofNatCode_zero_oracle (O : ℕ →. ℕ) (x : ℕ) :
    0 ∈ Code.eval O (Code.ofNatCode 0) x :=
  (mem_eval_ofNatCode_zero_iff O x 0).mpr rfl

/-- For every set oracle `X : Set ℕ` and input `x`, `0` is an output of program `0` relative to
`X.oracle`. -/
theorem zero_mem_eval_ofNatCode_zero (X : Set ℕ) (x : ℕ) :
    0 ∈ Code.eval X.oracle (Code.ofNatCode 0) x :=
  zero_mem_eval_ofNatCode_zero_oracle X.oracle x

end ZeroIndex

/-! ### Relativized diagonally non-computable functions -/

section DNCFunctions

/-- A total function `f : ℕ → ℕ` is diagonally non-computable relative to `X : Set ℕ` if at every
index `e`, `f e` differs from the halting output of the `e`-th single-oracle program on input `e`
relative to `X.oracle`. -/
def IsDNCRelativeTo (X : Set ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ e : ℕ, f e ∉ Code.eval X.oracle (Code.ofNatCode e) e

/-- Definitional unfolding of `IsDNCRelativeTo`. -/
theorem isDNCRelativeTo_def (X : Set ℕ) (f : ℕ → ℕ) :
    IsDNCRelativeTo X f = ∀ e : ℕ, f e ∉ Code.eval X.oracle (Code.ofNatCode e) e := by rfl

/-- Pointwise characterization of `IsDNCRelativeTo`. -/
theorem isDNCRelativeTo_iff {X : Set ℕ} {f : ℕ → ℕ} :
    IsDNCRelativeTo X f ↔ ∀ e : ℕ, f e ∉ Code.eval X.oracle (Code.ofNatCode e) e := Iff.rfl

/-- Program-indexed characterization of `IsDNCRelativeTo`. -/
theorem isDNCRelativeTo_iff_forall_code {X : Set ℕ} {f : ℕ → ℕ} :
    IsDNCRelativeTo X f ↔
      ∀ c : Code, f (Code.encodeCode c) ∉ Code.eval X.oracle c (Code.encodeCode c) := by
  rw [isDNCRelativeTo_iff]
  constructor
  · intro hf c
    simpa [Code.ofNatCode_encodeCode] using hf (Code.encodeCode c)
  · intro hc e
    simpa [Code.encodeCode_ofNatCode] using hc (Code.ofNatCode e)

/-- If `f` is diagonally non-computable relative to `X` and `y ∈ Φ_e^X(e)`, then `f e ≠ y`. -/
theorem IsDNCRelativeTo.ne_of_mem_eval {X : Set ℕ} {f : ℕ → ℕ} (hf : IsDNCRelativeTo X f)
    {e y : ℕ} (hy : y ∈ Code.eval X.oracle (Code.ofNatCode e) e) : f e ≠ y :=
  fun heq ↦ hf e (heq ▸ hy)

/-- Characterization of `IsDNCRelativeTo` by inequality against every halting diagonal value. -/
theorem isDNCRelativeTo_iff_forall_ne {X : Set ℕ} {f : ℕ → ℕ} :
    IsDNCRelativeTo X f ↔
      ∀ e y : ℕ, y ∈ Code.eval X.oracle (Code.ofNatCode e) e → f e ≠ y :=
  ⟨fun hf _ _ hy ↦ hf.ne_of_mem_eval hy, fun h e he ↦ h e (f e) he rfl⟩

/-- Zero-index obstruction: every `X`-DNC function satisfies `f 0 ≠ 0`. -/
theorem IsDNCRelativeTo.apply_zero_ne_zero {X : Set ℕ} {f : ℕ → ℕ} (hf : IsDNCRelativeTo X f) :
    f 0 ≠ 0 :=
  hf.ne_of_mem_eval (zero_mem_eval_ofNatCode_zero X 0)

/-- Zero-index obstruction: every `X`-DNC function satisfies `1 ≤ f 0`. -/
theorem IsDNCRelativeTo.one_le_apply_zero {X : Set ℕ} {f : ℕ → ℕ} (hf : IsDNCRelativeTo X f) :
    1 ≤ f 0 :=
  Nat.succ_le_of_lt (Nat.pos_of_ne_zero hf.apply_zero_ne_zero)

/-- Any function with `f 0 = 0` fails to be diagonally non-computable relative to any `X`. -/
theorem not_isDNCRelativeTo_of_apply_zero_eq_zero {X : Set ℕ} {f : ℕ → ℕ} (h0 : f 0 = 0) :
    ¬ IsDNCRelativeTo X f :=
  fun hf ↦ hf.apply_zero_ne_zero h0

/-- Every `X`-DNC function bounded strictly below `2` at `0` satisfies `f 0 = 1`. -/
theorem IsDNCRelativeTo.apply_zero_eq_one_of_lt_two {X : Set ℕ} {f : ℕ → ℕ}
    (hf : IsDNCRelativeTo X f) (hlt : f 0 < 2) : f 0 = 1 := by
  have h1 := hf.one_le_apply_zero
  omega

/-- If `h 0 ≤ 1`, then no function in `boundedSeqs h` is diagonally non-computable relative to
`X`. -/
theorem not_isDNCRelativeTo_of_mem_boundedSeqs_of_le_one {X : Set ℕ} {h : ℕ → ℕ}
    (hh : h 0 ≤ 1) {f : ℕ → ℕ} (hf : f ∈ boundedSeqs h) : ¬ IsDNCRelativeTo X f := by
  have hlt : f 0 < h 0 := mem_boundedSeqs_iff.mp hf 0
  exact not_isDNCRelativeTo_of_apply_zero_eq_zero (by omega)

/-- If `h 0 ≤ 1`, the intersection `boundedSeqs h ∩ {f | IsDNCRelativeTo X f}` is empty. -/
theorem boundedSeqs_inter_isDNCRelativeTo_eq_empty_of_le_one {X : Set ℕ} {h : ℕ → ℕ}
    (hh : h 0 ≤ 1) : boundedSeqs h ∩ {f | IsDNCRelativeTo X f} = ∅ := by
  ext f
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  exact fun hf ↦ not_isDNCRelativeTo_of_mem_boundedSeqs_of_le_one hh hf

/-- Diagonalization: no `X`-DNC function is computable relative to `{X.oracle}`. -/
theorem not_computableIn_of_isDNCRelativeTo {X : Set ℕ} {f : ℕ → ℕ}
    (hf : IsDNCRelativeTo X f) : ¬ ComputableIn {X.oracle} f := by
  intro hcomp
  obtain ⟨c, hc⟩ := Code.exists_code.mp (RecursiveIn.iff_nat.mp hcomp)
  have hmem : f (Code.encodeCode c) ∈ Code.eval X.oracle c (Code.encodeCode c) := by
    rw [hc]; exact Part.mem_some (f (Code.encodeCode c))
  exact (isDNCRelativeTo_iff_forall_code.mp hf) c hmem

/-- No `X`-DNC function is unrelativized computable. -/
theorem not_computable_of_isDNCRelativeTo {X : Set ℕ} {f : ℕ → ℕ}
    (hf : IsDNCRelativeTo X f) : ¬ Computable f :=
  fun hcomp ↦ not_computableIn_of_isDNCRelativeTo hf hcomp.computableIn

/-- Existence of $h$-bounded $\mathrm{DNC}^X$ functions: whenever `2 ≤ h n` for all `n`, there
exists `f ∈ boundedSeqs h` with `IsDNCRelativeTo X f`. -/
theorem exists_mem_boundedSeqs_and_isDNCRelativeTo {X : Set ℕ} {h : ℕ → ℕ}
    (hh : ∀ n, 2 ≤ h n) : ∃ f ∈ boundedSeqs h, IsDNCRelativeTo X f := by
  classical
  refine ⟨fun e ↦ if (0 : ℕ) ∈ Code.eval X.oracle (Code.ofNatCode e) e then 1 else 0,
    mem_boundedSeqs_iff.mpr fun e ↦ ?_, isDNCRelativeTo_iff.mpr fun e ↦ ?_⟩
  · have hhe : 2 ≤ h e := hh e
    by_cases h0 : (0 : ℕ) ∈ Code.eval X.oracle (Code.ofNatCode e) e <;>
      simp only [h0, ↓reduceIte] <;> omega
  · by_cases h0 : (0 : ℕ) ∈ Code.eval X.oracle (Code.ofNatCode e) e
    · rw [ite_eq_left h0]
      exact fun h1 ↦ absurd (Part.mem_unique h0 h1) (by decide)
    · rw [ite_eq_right h0]
      exact h0

/-- Existence of pointwise `≤ h`-bounded $\mathrm{DNC}^X$ functions whenever `1 ≤ h n` for all
`n`. -/
theorem exists_isLeBounded_and_isDNCRelativeTo {X : Set ℕ} {h : ℕ → ℕ}
    (hh : ∀ n, 1 ≤ h n) : ∃ f, IsLeBounded h f ∧ IsDNCRelativeTo X f := by
  obtain ⟨f, hf_b, hf_dnc⟩ :=
    exists_mem_boundedSeqs_and_isDNCRelativeTo (X := X) (h := fun n ↦ h n + 1)
      (fun n ↦ Nat.succ_le_succ (hh n))
  exact ⟨f, isLeBounded_iff_mem_boundedSeqs_add_one.mpr hf_b, hf_dnc⟩

/-- For every set oracle `X : Set ℕ`, there exists a diagonally non-computable function relative
to `X`. -/
theorem exists_isDNCRelativeTo (X : Set ℕ) : ∃ f : ℕ → ℕ, IsDNCRelativeTo X f :=
  let ⟨f, _, hf⟩ :=
    exists_mem_boundedSeqs_and_isDNCRelativeTo (X := X) (h := fun _ ↦ 2) (fun _ ↦ le_rfl)
  ⟨f, hf⟩

end DNCFunctions

/-! ### Diagonal collision bad strings and 2-smallness -/

section DncBadStrings

/-- The diagonal collision (bad-string) set $B_{\mathrm{DNC}}^X \subseteq \omega^{<\omega}$: finite
strings `σ` matching the halting diagonal output `Code.eval X.oracle (Code.ofNatCode e) e` at some
coordinate `e < σ.length`. -/
def dncBadStrings (X : Set ℕ) : Set (List ℕ) :=
  {σ | ∃ e : ℕ, ∃ he : e < σ.length, σ[e] ∈ Code.eval X.oracle (Code.ofNatCode e) e}

/-- Definitional unfolding of `dncBadStrings`. -/
theorem dncBadStrings_def (X : Set ℕ) :
    dncBadStrings X =
      {σ | ∃ e : ℕ, ∃ he : e < σ.length, σ[e] ∈ Code.eval X.oracle (Code.ofNatCode e) e} := by
  rfl

/-- Membership characterization of `dncBadStrings`. -/
theorem mem_dncBadStrings_iff {X : Set ℕ} {σ : List ℕ} :
    σ ∈ dncBadStrings X ↔
      ∃ e : ℕ, ∃ he : e < σ.length, σ[e] ∈ Code.eval X.oracle (Code.ofNatCode e) e := Iff.rfl

/-- The empty string avoids `dncBadStrings X` for every oracle `X`. -/
@[simp]
theorem nil_notMem_dncBadStrings (X : Set ℕ) : ([] : List ℕ) ∉ dncBadStrings X := by
  rintro ⟨_, he, _⟩; simp at he

/-- `dncBadStrings X` is upward closed under prefix extension (`<+:`). -/
theorem dncBadStrings_of_isPrefix {X : Set ℕ} {σ τ : List ℕ}
    (hpre : σ <+: τ) (hσ : σ ∈ dncBadStrings X) : τ ∈ dncBadStrings X := by
  obtain ⟨s, rfl⟩ := hpre
  obtain ⟨e, he, hmem⟩ := mem_dncBadStrings_iff.mp hσ
  refine mem_dncBadStrings_iff.mpr ⟨e, Nat.lt_of_lt_of_le he (by simp), ?_⟩
  simpa [List.getElem_append_left he] using hmem

/-- A one-step extension `σ ++ [a]` lies in `dncBadStrings X` iff either `σ ∈ dncBadStrings X`
already or `a` matches the diagonal output at index `σ.length`. -/
theorem append_singleton_mem_dncBadStrings_iff {X : Set ℕ} {σ : List ℕ} {a : ℕ} :
    σ ++ [a] ∈ dncBadStrings X ↔
      σ ∈ dncBadStrings X ∨ a ∈ Code.eval X.oracle (Code.ofNatCode σ.length) σ.length := by
  constructor
  · intro h
    obtain ⟨e, he, hmem⟩ := mem_dncBadStrings_iff.mp h
    by_cases hlt : e < σ.length
    · refine Or.inl (mem_dncBadStrings_iff.mpr ⟨e, hlt, ?_⟩)
      simpa [List.getElem_append_left hlt] using hmem
    · have heq : e = σ.length := by
        simp only [List.length_append, List.length_singleton] at he; omega
      subst heq
      exact Or.inr (by simpa using hmem)
  · rintro (hσ | ha)
    · exact dncBadStrings_of_isPrefix (List.prefix_append σ [a]) hσ
    · exact mem_dncBadStrings_iff.mpr ⟨σ.length, by simp, by simpa using ha⟩

/-- A function `f : ℕ → ℕ` is diagonally non-computable relative to `X` iff every finite initial
segment `σ` of `f` avoids `dncBadStrings X`. -/
theorem isDNCRelativeTo_iff_forall_isSeqPrefix_notMem {X : Set ℕ} {f : ℕ → ℕ} :
    IsDNCRelativeTo X f ↔ ∀ σ : List ℕ, IsSeqPrefix σ f → σ ∉ dncBadStrings X := by
  constructor
  · intro hf σ hσ hbad
    obtain ⟨e, he, hmem⟩ := mem_dncBadStrings_iff.mp hbad
    rw [isSeqPrefix_iff.mp hσ e he] at hmem
    exact hf e hmem
  · intro h e hmem
    refine h (seqPrefix f (e + 1)) (isSeqPrefix_seqPrefix f (e + 1)) ?_
    exact mem_dncBadStrings_iff.mpr ⟨e, by simp, by simpa using hmem⟩

/-- A function `f : ℕ → ℕ` is diagonally non-computable relative to `X` iff every length-`n`
initial segment `seqPrefix f n` avoids `dncBadStrings X`. -/
theorem isDNCRelativeTo_iff_forall_seqPrefix_notMem {X : Set ℕ} {f : ℕ → ℕ} :
    IsDNCRelativeTo X f ↔ ∀ n : ℕ, seqPrefix f n ∉ dncBadStrings X := by
  rw [isDNCRelativeTo_iff_forall_isSeqPrefix_notMem]
  exact ⟨fun h n ↦ h (seqPrefix f n) (isSeqPrefix_seqPrefix f n),
    fun h σ hσ ↦ (isSeqPrefix_iff_eq_seqPrefix.mp hσ) ▸ h σ.length⟩

/-- Membership in `dncBadStrings X` is computably enumerable relative to `{X.oracle}`. -/
theorem rePredIn_mem_dncBadStrings (X : Set ℕ) : REPredIn {X.oracle} (· ∈ dncBadStrings X) := by
  have hχ : ComputableIn₂ {X.oracle} (fun (_ : ℕ) z ↦ X.indicator 1 z) :=
    (Set.computableIn_indicator X).comp ComputableIn.snd
  have hevaln_raw := Code.computableIn_evaln hχ
  have hofNat : Primrec Code.ofNatCode := (Primrec.ofNat Code).of_eq fun _ ↦ rfl
  have hargs : Primrec fun p : (List ℕ × ℕ) × ℕ ↦ (0, p.1.2, Code.ofNatCode p.2, p.2) :=
    (Primrec.const 0).pair <| (Primrec.snd.comp Primrec.fst).pair <|
      (hofNat.comp Primrec.snd).pair Primrec.snd
  have hmap : Primrec (Option.map Code.Halt.output) :=
    Primrec.option_map Primrec.id (Code.Halt.primrec_output.comp Primrec.snd).to₂
  have hlhs : ComputableIn {X.oracle} (fun p : (List ℕ × ℕ) × ℕ ↦
      (Code.evaln (fun z ↦ some (X.indicator 1 z)) p.1.2 (Code.ofNatCode p.2) p.2).map
        Code.Halt.output) :=
    hmap.computableIn.comp (hevaln_raw.comp hargs.computableIn)
  have hrhs : Primrec fun p : (List ℕ × ℕ) × ℕ ↦ p.1.1[p.2]? :=
    Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  let P : (List ℕ × ℕ) → ℕ → Prop := fun q e ↦
    (Code.evaln (fun z ↦ some (X.indicator 1 z)) q.2 (Code.ofNatCode e) e).map
      Code.Halt.output = q.1[e]?
  have hstep : ComputablePredIn {X.oracle} (fun p : (List ℕ × ℕ) × ℕ ↦ P p.1 p.2) :=
    computablePredIn_eq hlhs hrhs.computableIn
  have hlen : Primrec fun q : List ℕ × ℕ ↦ q.1.length := Primrec.list_length.comp Primrec.fst
  have hbdd := computablePredIn_exists_lt_of_bound (P := P) hlen.computableIn hstep
  have hre := hbdd.rePredIn_exists_nat
  have hanswers : ∀ z y, some (X.indicator 1 z) = some y ↔ y ∈ X.oracle z := by simp [eq_comm]
  refine hre.of_eq fun σ ↦ ?_
  constructor
  · rintro ⟨k, e, he, hP⟩
    dsimp only [P] at hP
    rw [List.getElem?_eq_getElem he, Option.map_eq_some_iff] at hP
    obtain ⟨d, hd, hout⟩ := hP
    exact mem_dncBadStrings_iff.mpr ⟨e, he,
      (Code.mem_eval_iff_exists_evaln hanswers).mpr ⟨k, d, hd, hout⟩⟩
  · intro hmem
    obtain ⟨e, he, hy⟩ := mem_dncBadStrings_iff.mp hmem
    obtain ⟨k, d, hd, hout⟩ := (Code.mem_eval_iff_exists_evaln hanswers).mp hy
    refine ⟨k, e, he, ?_⟩
    dsimp only [P]
    rw [List.getElem?_eq_getElem he, Option.map_eq_some_iff]
    exact ⟨d, hd, hout⟩

/-- Membership in `dncBadStrings X` is $\Sigma_1^0(X)$. -/
theorem isSigma_one_mem_dncBadStrings (X : Set ℕ) :
    TauCeti.ArithmeticalHierarchy.IsSigma X 1 (· ∈ dncBadStrings X) :=
  rePredIn_singleton_oracle_iff_isSigma_one.mp (rePredIn_mem_dncBadStrings X)

/-- Core $2$-bushy closure theorem for `dncBadStrings X`: if `dncBadStrings X` is `2`-big above
`σ`, then `σ ∈ dncBadStrings X`. -/
theorem mem_dncBadStrings_of_isBigAbove_two {X : Set ℕ} {σ : List ℕ}
    (hbig : IsBigAbove 2 σ (dncBadStrings X)) : σ ∈ dncBadStrings X := by
  classical
  rcases isBigAbove_iff.mp hbig with ⟨T, hfin, hbushy, hleaves⟩
  obtain ⟨_, hstem, hbranch⟩ := isBushyAbove_iff.mp hbushy
  let M : ℕ := hfin.toFinset.sup List.length
  have hleM : ∀ τ ∈ T, τ.length ≤ M := fun τ hτ ↦
    Finset.le_sup (f := List.length) (hfin.mem_toFinset.mpr hτ)
  have hmain : ∀ d : ℕ, ∀ τ ∈ T, σ <+: τ → M - τ.length ≤ d → τ ∈ dncBadStrings X := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro τ hτ hστ hd
      by_cases hleaf : IsTreeLeaf T τ
      · exact hleaves (mem_treeLeaves_iff.mpr hleaf)
      · have hcard : (1 : ℕ∞) < (immediateChildren T τ).encard :=
          lt_of_lt_of_le (by decide : (1 : ℕ∞) < 2) (hbranch τ hτ hστ hleaf)
        obtain ⟨c₁, c₂, hc₁, hc₂, hne⟩ := Set.one_lt_encard_iff.mp hcard
        obtain ⟨hc₁T, a₁, rfl⟩ := mem_immediateChildren_iff.mp hc₁
        obtain ⟨hc₂T, a₂, rfl⟩ := mem_immediateChildren_iff.mp hc₂
        have ha_ne : a₁ ≠ a₂ := fun heq ↦ hne (heq ▸ rfl)
        have hMτ : τ.length < M :=
          lt_of_lt_of_le (by simp : τ.length < (τ ++ [a₁]).length) (hleM _ hc₁T)
        have hbad₁ : τ ++ [a₁] ∈ dncBadStrings X :=
          ih (M - (τ ++ [a₁]).length) (by simp; omega) (τ ++ [a₁]) hc₁T
            (hστ.trans (List.prefix_append τ [a₁])) le_rfl
        have hbad₂ : τ ++ [a₂] ∈ dncBadStrings X :=
          ih (M - (τ ++ [a₂]).length) (by simp; omega) (τ ++ [a₂]) hc₂T
            (hστ.trans (List.prefix_append τ [a₂])) le_rfl
        rcases append_singleton_mem_dncBadStrings_iff.mp hbad₁ with hτbad | ha₁
        · exact hτbad
        · rcases append_singleton_mem_dncBadStrings_iff.mp hbad₂ with hτbad | ha₂
          · exact hτbad
          · exact absurd (Part.mem_unique ha₁ ha₂) ha_ne
  exact hmain (M - σ.length) σ (hasTreeStem_iff.mp hstem).1 (List.prefix_refl σ) le_rfl

/-- `dncBadStrings X` is `2`-bushy-closed: it is `2`-big above `σ` iff `σ ∈ dncBadStrings X`. -/
theorem isBigAbove_two_dncBadStrings_iff {X : Set ℕ} {σ : List ℕ} :
    IsBigAbove 2 σ (dncBadStrings X) ↔ σ ∈ dncBadStrings X :=
  ⟨mem_dncBadStrings_of_isBigAbove_two, isBigAbove_of_mem 2⟩

/-- `dncBadStrings X` is `2`-small above `σ` iff `σ ∉ dncBadStrings X`. -/
theorem isSmallAbove_two_dncBadStrings_iff {X : Set ℕ} {σ : List ℕ} :
    IsSmallAbove 2 σ (dncBadStrings X) ↔ σ ∉ dncBadStrings X :=
  isSmallAbove_iff.trans (not_congr isBigAbove_two_dncBadStrings_iff)

/-- **2-Smallness of the $\mathrm{DNC}^X$ bad-string set.** For every finite string
`σ ∉ dncBadStrings X`, `dncBadStrings X` is `2`-small above `σ`. -/
theorem isSmallAbove_two_dncBadStrings_of_notMem {X : Set ℕ} {σ : List ℕ}
    (hσ : σ ∉ dncBadStrings X) : IsSmallAbove 2 σ (dncBadStrings X) :=
  isSmallAbove_two_dncBadStrings_iff.mpr hσ

/-- For every set oracle `X : Set ℕ`, `dncBadStrings X` is `2`-small above the empty string `[]`. -/
theorem isSmallAbove_two_nil_dncBadStrings (X : Set ℕ) :
    IsSmallAbove 2 [] (dncBadStrings X) :=
  isSmallAbove_two_dncBadStrings_of_notMem (nil_notMem_dncBadStrings X)

/-- One-step avoidance: from any string `σ ∉ dncBadStrings X` and branching threshold `2 ≤ m`,
there exists `a < m` such that `σ ++ [a] ∉ dncBadStrings X`. -/
theorem exists_append_lt_notMem_dncBadStrings {X : Set ℕ} {σ : List ℕ} {m : ℕ}
    (hσ : σ ∉ dncBadStrings X) (hm : 2 ≤ m) :
    ∃ a < m, σ ++ [a] ∉ dncBadStrings X := by
  by_cases h0 : (0 : ℕ) ∈ Code.eval X.oracle (Code.ofNatCode σ.length) σ.length
  · refine ⟨1, by omega, fun hbad ↦ ?_⟩
    rcases append_singleton_mem_dncBadStrings_iff.mp hbad with hbadσ | h1
    · exact hσ hbadσ
    · exact absurd (Part.mem_unique h0 h1) (by decide)
  · refine ⟨0, by omega, fun hbad ↦ ?_⟩
    rcases append_singleton_mem_dncBadStrings_iff.mp hbad with hbadσ | h0'
    · exact hσ hbadσ
    · exact h0 h0'

end DncBadStrings

/-! ### Sharpness and nontrivial positive and negative witnesses -/

section Witnesses

/-- Exact characterization of length-`1` bad strings: `[a] ∈ dncBadStrings X ↔ a = 0`. -/
theorem singleton_mem_dncBadStrings_iff (X : Set ℕ) (a : ℕ) :
    [a] ∈ dncBadStrings X ↔ a = 0 := by
  have heq : [a] = [] ++ [a] := rfl
  rw [heq, append_singleton_mem_dncBadStrings_iff]
  simp only [nil_notMem_dncBadStrings, false_or, List.length_nil]
  exact mem_eval_ofNatCode_zero_iff X.oracle 0 a

/-- Positive witness for `dncBadStrings`: `[0] ∈ dncBadStrings X` for every set oracle `X`. -/
theorem singleton_zero_mem_dncBadStrings (X : Set ℕ) : [0] ∈ dncBadStrings X :=
  (singleton_mem_dncBadStrings_iff X 0).mpr rfl

/-- Negative nontrivial witness for `dncBadStrings`: `[1] ∉ dncBadStrings X` for every oracle
`X`. -/
theorem singleton_one_notMem_dncBadStrings (X : Set ℕ) : [1] ∉ dncBadStrings X := by
  rw [singleton_mem_dncBadStrings_iff]
  decide

/-- Positive existential witness for `dncBadStrings`. -/
theorem exists_mem_dncBadStrings (X : Set ℕ) : ∃ σ : List ℕ, σ ∈ dncBadStrings X :=
  ⟨[0], singleton_zero_mem_dncBadStrings X⟩

/-- Negative nontrivial existential witness for `dncBadStrings`. -/
theorem exists_notMem_dncBadStrings (X : Set ℕ) : ∃ σ : List ℕ, σ ≠ [] ∧ σ ∉ dncBadStrings X :=
  ⟨[1], by decide, singleton_one_notMem_dncBadStrings X⟩

/-- Sharpness of `k = 2`: `dncBadStrings X` is `1`-big above `[]` for every oracle `X`,
witnessed by `heightOneTree [] {0}`. -/
theorem isBigAbove_one_nil_dncBadStrings (X : Set ℕ) :
    IsBigAbove 1 [] (dncBadStrings X) := by
  refine isBigAbove_iff.mpr ⟨heightOneTree [] {0}, finite_heightOneTree (Set.finite_singleton 0),
    isBushyAbove_heightOneTree (by rw [Set.encard_singleton]; rfl), ?_⟩
  intro τ hτ
  rcases treeLeaves_heightOneTree_subset (⟨0, rfl⟩ : ({0} : Set ℕ).Nonempty) hτ with
    ⟨a, ha, rfl⟩
  rw [Set.mem_singleton_iff.mp ha]
  exact singleton_zero_mem_dncBadStrings X

/-- Sharpness of `k = 2`: `dncBadStrings X` is not `1`-small above `[]` for any oracle `X`. -/
theorem not_isSmallAbove_one_nil_dncBadStrings (X : Set ℕ) :
    ¬ IsSmallAbove 1 [] (dncBadStrings X) :=
  fun h ↦ isSmallAbove_iff.mp h (isBigAbove_one_nil_dncBadStrings X)

/-- Negative witness for `IsDNCRelativeTo`: the constant-zero function is never `X`-DNC. -/
theorem not_isDNCRelativeTo_const_zero (X : Set ℕ) : ¬ IsDNCRelativeTo X (fun _ ↦ 0) :=
  not_isDNCRelativeTo_of_apply_zero_eq_zero rfl

/-- Negative existential witness for `IsDNCRelativeTo`. -/
theorem exists_not_isDNCRelativeTo (X : Set ℕ) : ∃ f : ℕ → ℕ, ¬ IsDNCRelativeTo X f :=
  ⟨fun _ ↦ 0, not_isDNCRelativeTo_const_zero X⟩

end Witnesses

end Computability
